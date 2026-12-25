# -*- coding: utf-8 -*-
"""
Cover me! – wbudowuje okładki w istniejące pliki MP3 i FLAC.
Najpierw szuka oficjalnej okładki singla lub albumu (Deezer), a gdy nie ma pewnej, bierze miniaturkę z YouTube,
dokładnie tak jak yt-dlp z --embed-thumbnail (czyli tak jak YTD).

Skąd wie, który to film:
  1. link zapisany w tagach MP3 (yt-dlp --embed-metadata zapisuje go w purl/comment),
  2. ID filmu w nazwie pliku, np. "Tytuł [dQw4w9WgXcQ].mp3",
  3. wyszukiwanie w YouTube po tytule, porównane z długością nagrania,
  4. rozpoznanie utworu przez AcoustID, a gdy nie zna, przez Shazam, i ponowne wyszukanie.
     Gdy nadal nie ma pewności, program nic nie wbudowuje, tylko pyta.
Przy okazji zapisuje w pliku link do filmu i poprawia tytuł.

Wymaga yt-dlp.exe i ffmpeg.exe (te same, których używa YTD),
do Shazama biblioteki: pip install shazamio-core,
a do AcoustID dwóch kluczy: aplikacji i użytkownika (Ustawienia) i ffmpeg z chromaprint albo fpcalc.exe,
a do przeciągania plików na okno: pip install tkinterdnd2

Created by IT Guy – itguy.com.pl, github.com/nyorbee
"""
import asyncio
import base64
import difflib
import html
import itertools
import json
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed

import tkinter as tk
from tkinter import font as tkfont
from tkinter import filedialog, messagebox, ttk

APP_NAME = "CoverMe"
APP_TITLE = "Cover me!"
OLD_NAME = "Okladnik"               # tak program nazywał się do wersji 1.8
APP_VERSION = "2.4.5"
FB_URL = "https://www.facebook.com/ajtiguy"
GH_URL = "https://github.com/nyorbee"
WWW_URL = "https://itguy.com.pl"
WIN = sys.platform == "win32"
NO_WINDOW = 0x08000000 if WIN else 0

PORT = 47613                       # tylko 127.0.0.1: kolejne pliki trafiają do otwartego okna
HELLO = b"COVERME1\n"
WORKERS = 3
SHAZAM_MAX = 15 * 60                # dłuższych nagrań nie rozpoznaje samo, tylko na żądanie
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) CoverMe/" + APP_VERSION}

FONT = "Segoe UI"
# w jednym motywie żaden kolor się nie powtarza, bo po nich set_theme rozpoznaje, co na co zamienić
# zielony = rusza i gotowe, niebieski = w trakcie, żółty = do wyboru, czerwony = tylko błędy
THEMES = {
    "light": dict(C_BG="#e9edf2", C_CARD="#fbfcfd", C_LINE="#a9b4c0", C_INPUT="#ffffff", C_RULE="#d3dae2", C_EMPTY="#dce2e9", C_ROW="#f3f6f9",
                  C_TEXT="#10161d", C_MUTED="#4a5563", C_DIS="#6f7a87", C_ACCENT="#0a6fb5", C_ACCENT_H="#085a94", C_ACCENT_FG="#fffffd",
                  C_BTN="#d2dbe5", C_BTN_H="#bccad8", C_SEL="#bfdcf2", C_SEL_FG="#0b1118", C_ASK="#ffc61a", C_ASK_FG="#111113", C_WORK="#0a5fa0",
                  C_RED="#b3201b", C_GREEN="#0c6b35", C_YELLOW="#7a4b00", C_VIOLET="#6a3aa0", C_ORANGE="#9a4a00", C_BAR="#0f1319", C_BAR_FG="#fffffb"),
    "dark": dict(C_BG="#0f1318", C_CARD="#161c23", C_LINE="#3d4d5e", C_INPUT="#0d1116", C_RULE="#2c3844", C_EMPTY="#243040", C_ROW="#19202a",
                 C_TEXT="#eef0f3", C_MUTED="#a9b1bc", C_DIS="#7d8794", C_ACCENT="#1fc8ff", C_ACCENT_H="#62dbff", C_ACCENT_FG="#03141c",
                 C_BTN="#263443", C_BTN_H="#34475a", C_SEL="#24506b", C_SEL_FG="#fffffb", C_ASK="#ffc61a", C_ASK_FG="#111113", C_WORK="#1fc8fe",
                 C_RED="#f58a90", C_GREEN="#7fd88f", C_YELLOW="#ffcb6b", C_VIOLET="#c792ea", C_ORANGE="#f5a35c", C_BAR="#0b0e12", C_BAR_FG="#fffffd")}
THEME = {"code": "dark"}
TEXT_SIZES = {100: "normalny", 115: "większy", 130: "duży", 150: "bardzo duży"}
globals().update(THEMES["dark"])

# kolejność jak w yt-dlp: najlepsza nazwa, najpierw webp, potem jpg
THUMB_NAMES = ("maxresdefault", "hq720", "sddefault", "hqdefault", "0", "mqdefault", "default")


class Stopped(Exception):
    pass


class AppError(Exception):
    pass


class LimitError(AppError):
    """Shazam każe zwolnić."""


class ShazamPace:
    """Wspólne tempo pytania Shazama dla całego programu (limit jest na adres IP, nie na okno)."""
    MIN_GAP, MAX_GAP, PAUSE = 3.0, 20.0, 300
    lock = threading.Lock()
    gap = MIN_GAP
    next_at = 0.0
    blocked_until = 0.0

    @classmethod
    def blocked(cls):
        return max(0, int(cls.blocked_until - time.monotonic()))

    @classmethod
    def ok(cls):
        cls.gap = max(cls.MIN_GAP, cls.gap * 0.9)
        cls.next_at = time.monotonic() + cls.gap

    @classmethod
    def slow_down(cls, seconds):
        cls.gap = min(cls.MAX_GAP, cls.gap * 2)
        cls.next_at = time.monotonic() + seconds


# ------------------------------------------------------------------ pomocnicze

def resource_path(name):
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), name)


LANG = {"code": "pl"}
LANGS = (("pl", "Polski"), ("en", "English"))
COVER_WORDS, OFFICIAL_WORDS = ("okładka", "cover"), ("oficjalna okładka", "official cover")     # nie tłumaczyć
EN = {                                                # polski: angielski; {} wypełnia program
    "Windows nie przeniósł pliku do Kosza (kod {})": "Windows did not move the file to the Recycle Bin (code {})",
    "Dociągnij okładkę": "Get cover art",
    "Dociągnij okładki do muzyki w folderze": "Get cover art for music in this folder",
    "Dociągnij okładki do muzyki w tym folderze": "Get cover art for music in this folder",
    "długość nieznana": "unknown length",
    "ta sama długość": "same length",
    "film o {} dłuższy": "video is {} longer",
    "film o {} krótszy": "video is {} shorter",
    "Zgodność z plikiem": "Compared to your file",
    "inna wersja? ": "another version? ",
    "Nie znalazłem {} – wskaż w Ustawieniach": "{} not found – set its location in Settings",
    "Nie da się uruchomić {}: {}": "Cannot run {}: {}",
    "{} nie odpowiedział przez {} s": "{} did not respond for {} s",
    "To nie wygląda na poprawny plik muzyczny": "This does not look like a valid music file",
    "Wbudowuję okładkę": "Embedding the cover",
    "Zapisuję tagi": "Saving tags",
    "nieznany błąd": "unknown error",
    "Sprawdzam plik": "Verifying the file",
    "Okładka się nie zapisała – oryginał bez zmian": "The cover was not saved – original left unchanged",
    "Dźwięk po zapisie się nie zgadza – oryginał bez zmian": "Audio does not match after saving – original left unchanged",
    "Plik jest zajęty lub tylko do odczytu (może gra w odtwarzaczu?)": "The file is in use or read-only (maybe it is playing?)",
    "Nie da się zapisać: {}": "Cannot save: {}",
    "Ten link do obrazka jest ucięty": "This image link is cut off",
    "Nie ma takiego pliku. Wklej link zaczynający się od http albo wybierz obrazek z dysku":
        "No such file. Paste a link starting with http or pick an image from disk",
    "To nie jest obrazek, który da się odczytać": "This is not a readable image",
    "Strona nie chce dać tego obrazka (błąd {}). Zapisz go na dysk i wybierz z pliku":
        "The site refuses to serve this image (error {}). Save it to disk and pick the file",
    "Nie da się pobrać z tego linku": "Cannot download from this link",
    "To link do strony, a nie do obrazka. Kliknij obrazek prawym → „Kopiuj adres obrazu”":
        "This is a link to a page, not an image. Right-click the image → “Copy image address”",
    "Okładki nie udało się usunąć – oryginał bez zmian": "The cover could not be removed – original left unchanged",
    "Nie da się przerobić miniaturki: ": "Cannot convert the thumbnail: ",
    "Pobieram okładkę": "Downloading the cover",
    "Zamieniam na PNG": "Converting to PNG",
    "Pobieram przez yt-dlp": "Downloading with yt-dlp",
    "Brak połączenia z YouTube: {}": "No connection to YouTube: {}",
    "Nie ma miniaturki dla tego filmu": "This video has no thumbnail",
    "Deezer nie odpowiada": "Deezer is not responding",
    "Deezer: za dużo zapytań": "Deezer: too many requests",
    "Sprawdzam, kto wykonuje": "Checking who the artist is",
    "Pobieram oficjalną okładkę": "Downloading the official cover",
    "Szukam oficjalnej okładki": "Looking for the official cover",
    "cover, więc bez okładki oryginału ({})": "cover version, so the original's artwork was not used ({})",
    "oficjalna okładka: {} – {}": "official cover: {} – {}",
    "oficjalna okładka": "official cover",
    "Brak biblioteki do Shazama: pip install shazamio-core": "Shazam library missing: pip install shazamio-core",
    "Rozpoznaję przez Shazam ({}/{})": "Identifying with Shazam ({}/{})",
    "Shazam: nie da się odczytać fragmentu nagrania": "Shazam: cannot read a part of the recording",
    "Shazam: limit zapytań, przerwa jeszcze {}": "Shazam: request limit, {} left",
    "Shazam każe zwolnić, czekam {} s": "Shazam asks to slow down, waiting {} s",
    "Shazam: błąd {}": "Shazam: error {}",
    "Shazam: brak odpowiedzi ({})": "Shazam: no response ({})",
    "kod {}": "code {}",
    "AcoustID: ten ffmpeg nie ma chromaprint – wrzuć fpcalc.exe obok niego":
        "AcoustID: this ffmpeg has no chromaprint – put fpcalc.exe next to it",
    "AcoustID: nie da się policzyć odcisku nagrania": "AcoustID: cannot fingerprint the recording",
    "błąd {}": "error {}",
    "brakuje klucza użytkownika – dodaj go w Ustawieniach": "user key missing – add it in Settings",
    "serwer nie przyjął klucza użytkownika ({})": "the server rejected the user key ({})",
    "serwer nie przyjął klucza aplikacji ({})": "the server rejected the application key ({})",
    "AcoustID: brak odpowiedzi ({})": "AcoustID: no response ({})",
    "Rozpoznaję przez AcoustID": "Identifying with AcoustID",
    "{} nie rozpoznał": "{} did not recognise it",
    "Nie mam zapisanej starej nazwy tego pliku": "The old name of this file was not saved",
    "Tagi przywrócone, ale plik „{}” już jest w folderze": "Tags restored, but “{}” already exists in the folder",
    "tagi: ": "tags: ",
    "(brak)": "(none)",
    "Czytam tagi": "Reading tags",
    "Pliku już nie ma": "The file is gone",
    "Nie ma pewnej oficjalnej okładki": "No certain official cover",
    "tytuł bez dopisku wydania: ": "title without the release note: ",
    "tagi były na odwrót, teraz: {} – {}": "tags were swapped, now: {} – {}",
    "Sprawdzam tagi": "Checking tags",
    "poprawione tagi: ": "corrected tags: ",
    "Szukam wykonawcy": "Looking for the artist",
    "wybrane ręcznie": "picked manually",
    "link zapisany w pliku": "link saved in the file",
    "Sprawdzam nazwę pliku": "Checking the file name",
    "ID w nazwie pliku": "ID in the file name",
    "filmu nie znalazłem, więc bez linku": "video not found, so no link",
    "Nie znalazłem, ale plik miał już okładkę, więc zostaje": "Not found, but the file already had a cover, so it stays",
    "nowa nazwa": "new name",
    "Sprawdzam tytuł": "Checking the title",
    "obecna okładka zostaje ({})": "the current cover stays ({})",
    "okładka z YouTube": "cover from YouTube",
    "tytuł: ": "title: ",
    "wykonawca: ": "artist: ",
    "dopisany link": "link added",
    "Zmieniam nazwę": "Renaming",
    "nazwa bez zmian ({})": "name unchanged ({})",
    "tagi bez zmian ({})": "tags unchanged ({})",
    "Nazwa bez zmian: {}": "Name unchanged: {}",
    "dopisany wykonawca: {}": "artist added: {}",
    "usunięte „Release” z nazwy": "“Release” removed from the name",
    "Szukam w YouTube": "Searching YouTube",
    "znalezione: ": "found: ",
    "Porównuję z okładką w pliku": "Comparing with the cover in the file",
    "po okładce, która już była: ": "by the cover that was already there: ",
    "Szukam rozpoznanego utworu": "Searching for the identified song",
    "\nNazwa pliku mówi co innego, więc sprawdź": "\nThe file name says something else, so please check",
    "\nTo może być inna wersja, więc sprawdź": "\nThis may be another version, so please check",
    "\nfilm: ": "\nvideo: ",
    "Czeka na Start": "Waiting for Start",
    "Dodaj pliki": "Add files",
    "Dodaj folder": "Add folder",
    "Sprawdź duble": "Find duplicates",
    "Wyczyść listę": "Clear list",
    "Ustawienia": "Settings",
    "Dodaj do prawego kliku": "Add to right-click menu",
    "Wybierz ręcznie": "Pick manually",
    "Ponów nieudane": "Retry failed",
    "Zatrzymaj": "Stop",
    "Podgląd okładki": "Cover preview",
    "Użyj tej okładki": "Use this cover",
    "Inna okładka…": "Another cover…",
    "Pokaż w folderze": "Show in folder",
    "Odtwórz": "Play",
    "Podmieniaj obecne okładki na oficjalne, gdy są": "Replace covers with official ones if found",
    "Szukaj:": "Search:",
    "Co się dzieje": "Status",
    "Plik": "File",
    "Kopiuj tytuł": "Copy title",
    "Zmień nazwę…": "Rename…",
    "Szukaj w YouTube": "Search on YouTube",
    "Pomiń, nic więcej się nie da": "Skip, nothing more to do",
    "Przywróć starą nazwę i tagi": "Restore old name and tags",
    "Ściągnij okładkę od nowa": "Download the cover again",
    "Pokaż tagi": "Show tags",
    "Przywróć oryginalną okładkę": "Restore original cover",
    "Własna okładka: plik lub link…": "Custom cover: file or link…",
    "Usuń okładkę": "Remove cover",
    "Upuść tutaj pliki albo foldery": "Drop files or folders here",
    "Muzyka": "Music",
    "Wybierz pliki": "Choose files",
    "Folder z muzyką (razem z podfolderami)": "Music folder (including subfolders)",
    "plików: {}": "files: {}",
    "włączone: ": "enabled: ",
    "Czeka": "Waiting",
    "Zaraz rusza": "Starting soon",
    "Limit Shazama, wznowię za {}": "Shazam limit, resuming in {}",
    "Czeka na rozpoznanie": "Waiting for identification",
    "Wrócę po przerwie Shazama": "Will retry after the Shazam break",
    "Gotowe": "Done",
    "Ma już okładkę": "Already has a cover",
    "Nie rozpoznane – wybierz": "Not identified – pick one",
    "Błąd": "Error",
    "Zatrzymane": "Stopped",
    "Już kompletny": "Already complete",
    ", nowa nazwa": ", new name",
    "Nie znalazłem, okładka już była": "Not found, kept the current cover",
    "Nie znalazłem – wklej link": "Not found – paste a link",
    "wbudowane: {}": "embedded: {}",
    "bez zmian": "unchanged",
    "do wyboru": "to pick",
    "błędy": "errors",
    "zatrzymane": "stopped",
    "pominięte": "skipped",
    "Szukam plików z muzyką…": "Looking for music files…",
    "Nie było tam nowych plików MP3 ani FLAC": "No new MP3 or FLAC files there",
    "Pracuję: {} z {}": "Working: {} of {}",
    ", na Start czeka: {}": ", waiting for Start: {}",
    "Na liście: {}. Kliknij Start albo Sprawdź duble.": "On the list: {}. Click Start or Find duplicates.",
    "Koniec: ": "Finished: ",
    ", nowe oficjalne okładki: {}": ", new official covers: {}",
    "Przeciągnij tu pliki albo foldery, albo użyj przycisków u góry. Nic nie ruszy, dopóki nie klikniesz Start.":
        "Drop files or folders here, or use the buttons above. Nothing runs until you click Start.",
    "Dodaj pliki albo folder. Nic nie ruszy, dopóki nie klikniesz Start.": "Add files or a folder. Nothing runs until you click Start.",
    "Wybierz ręcznie ({})": "Pick manually ({})",
    "▶  Wymuś od nowa": "▶  Force again",
    "▶  Start: okładki": "▶  Start: covers",
    "Pokaż tylko bez okładki": "Only without a cover",
    "Pokaż tylko bez okładki ({})": "Only without a cover ({})",
    "Widok:": "View:",
    ", zaraz się zamknę": ", closing in a moment",
    "=== KONIEC": "=== FINISHED",
    "Brak okładki": "No cover",
    "Wczytuję…": "Loading…",
    "Wczytuję propozycję…": "Loading the suggestion…",
    "Nie rozpoznane": "Not identified",
    "Rozpoznane ({}):\n{}\n\n": "Identified ({}):\n{}\n\n",
    "Rozpoznane ({}): {}": "Identified ({}): {}",
    "Nie znalazłem filmu. Kliknij „Inna okładka…” i wklej link.": "No video found. Click “Another cover…” and paste a link.",
    "Najbliższy wynik z YouTube": "Closest YouTube result",
    "Propozycja": "Suggestion",
    "Nie da się pokazać": "Cannot be shown",
    "Cofnij pominięcie": "Undo skip",
    "Pominięty – zrobione, co się dało": "Skipped – nothing more to do",
    "Nie udało się zapisać listy pominiętych:\n{}": "Could not save the skip list:\n{}",
    "Pominięte: {}. Start ich nie ruszy.": "Skipped: {}. Start will leave them alone.",
    "Znowu do zrobienia: {}": "Back on the to-do list: {}",
    "Przywracam starą nazwę i tagi": "Restoring the old name and tags",
    "Przywrócony, Start go nie ruszy": "Restored, Start will leave it alone",
    "Usunąć okładki z {}?": "Remove covers from {}?",
    "Okładka usunięta – dwuklik, żeby wybrać inną": "Cover removed – double-click to pick another",
    "Usuwam okładkę": "Removing the cover",
    "Przywracam oryginalną okładkę": "Restoring the original cover",
    "Oryginalna okładka, Start jej nie ruszy": "Original cover, Start will leave it alone",
    "Ten plik nie ma okładki i nie mam jej kopii": "This file has no cover and there is no copy of one",
    "Nie mam kopii oryginalnej okładki, a w pliku nie ma linku do filmu": "No copy of the original cover, and the file has no video link",
    ", czeka na Start": ", waiting for Start",
    "BEZ ZMIAN": "UNCHANGED",
    "ZROBIONE": "DONE",
    "DO WYBORU": "TO PICK",
    "BŁĄD": "ERROR",
    "ZATRZYMANE": "STOPPED",
    "RĘCZNIE": "MANUAL",
    "nazwa: ": "name: ",
    "Nie udało się dodać wpisu:\n{}": "Could not add the entry:\n{}",
    "Skopiowane: ": "Copied: ",
    "Gdzie szukać dubli (razem z podfolderami)": "Where to look for duplicates (including subfolders)",
    "Program jeszcze pracuje. Zamknąć?\n\nPliki, których nie skończył, zostaną bez zmian.":
        "The program is still working. Close it?\n\nFiles it has not finished will stay unchanged.",
    "Wybierz okładkę": "Pick a cover",
    "Szukaj": "Search",
    "Rozpoznaj utwór": "Identify song",
    "Pomiń": "Skip",
    "Otwórz film": "Open video",
    "albo wklej link:": "or paste a link:",
    "Okładka dokładnie z tego filmu": "Cover from exactly this video",
    "Długość": "Length",
    "Film": "Video",
    "Kanał": "Channel",
    "Zgodność": "Match",
    "Długość pliku: {}": "File length: {}",
    "Jeszcze nie rozpoznane. Gdy sam wybierzesz, przerwę rozpoznawanie.":
        "Not identified yet. If you pick one yourself, identification stops.",
    "Utwór nierozpoznany": "Song not identified",
    "Program właśnie sam znalazł okładkę. Możesz ją zostawić (Pomiń) albo zmienić.":
        "The program has just found a cover. Keep it (Skip) or change it.",
    "Nic nie znalazłem": "Nothing found",
    "Szukam w YouTube… (kilka sekund)": "Searching YouTube… (a few seconds)",
    "Rozpoznaję utwór…": "Identifying the song…",
    "Szukam: ": "Searching: ",
    "Zaznacz film na liście albo wklej link": "Select a video on the list or paste a link",
    "Program właśnie zapisuje ten plik, spróbuj za sekundę": "The program is saving this file, try again in a second",
    "Zmień nazwę": "Rename",
    "Teraz: ": "Now: ",
    "Popraw też tagi: przed „ - ” wykonawca, po nim tytuł": "Fix tags too: artist before “ - ”, title after it",
    "Zmień i szukaj ponownie": "Rename and search again",
    "Anuluj": "Cancel",
    "Przywróć obecną": "Reset to current",
    "Wpisz nazwę": "Enter a name",
    "Taki plik już jest w tym folderze, zmień coś w nazwie": "This file already exists in the folder, change the name",
    "To jest obecna nazwa": "This is the current name",
    "Windows nie pozwala na niektóre znaki, więc będzie: {}": "Windows does not allow some characters, so it will be: {}",
    "Popraw, jeśli chcesz, i wciśnij Enter": "Edit if you like and press Enter",
    "Nie da się zmienić nazwy: {}": "Cannot rename: {}",
    "Zapisuję tagi…": "Saving tags…",
    "Nazwa zmieniona, ale tagi zostały stare:\n{}": "Renamed, but the old tags stayed:\n{}",
    "Własna okładka": "Custom cover",
    "Ta sama okładka dla {}": "The same cover for {}",
    "Wklej link do obrazka albo wybierz plik z dysku:": "Paste an image link or choose a file from disk:",
    "Z dysku…": "From disk…",
    "Wstaw okładkę": "Insert cover",
    "Tu będzie podgląd": "The preview will appear here",
    "Wybierz obrazek": "Choose an image",
    "Obrazki": "Images",
    "Wszystkie": "All files",
    "Pobieram obrazek…": "Downloading the image…",
    "Wczytuję obrazek…": "Loading the image…",
    "Nie udało się": "It did not work",
    ", mały obrazek, może być nieostry": ", small image, may look blurry",
    "Wstawiam własną okładkę": "Inserting the custom cover",
    "Własna okładka wstawiona": "Custom cover inserted",
    "Tagi": "Tags",
    "Tagi ({})": "Tags ({})",
    "Zielone: program zmienił nazwę albo tagi. Kolumna „Było” pokazuje poprzednie.":
        "Green: the program changed the name or tags. The “Before” column shows the old ones.",
    "Zamknij": "Close",
    "Czytam tagi… 0%": "Reading tags… 0%",
    "Przed zmianą": "Before the change",
    "Teraz": "Now",
    "Było": "Before",
    "Tytuł": "Title",
    "Wykonawca": "Artist",
    "Nie da się odczytać": "Cannot be read",
    "tagi takie same": "same tags",
    "Czytam tagi… {}%": "Reading tags… {}%",
    "Program nie ma zapisanych zmian tego pliku (pamięta je od wersji 1.9)": "No saved changes for this file",
    "Zielone: zmienione przez program": "Green: changed by the program",
    "Zmienione przez program: {} z {}": "Changed by the program: {} of {}",
    "jest, zwykła (np. z YouTube)": "yes, regular (e.g. from YouTube)",
    "własna, wstawiona ręcznie": "custom, inserted manually",
    "oficjalna": "official",
    "brak": "none",
    "Nazwa pliku": "File name",
    "Rok": "Year",
    "Okładka": "Cover",
    "Dźwięk": "Audio",
    "Duble": "Duplicates",
    "lepszą jakość (wyższe kb/s)": "better quality (higher kbps)",
    "mniejszy plik": "smaller file",
    "Zostawiaj:": "Keep:",
    "Klik w plik: zostaje / do Kosza.  Dwuklik: posłuchaj.": "Click a file: keep / Recycle Bin.  Double-click: listen.",
    "Szukam plików…": "Looking for files…",
    "Popraw nazwy tych, co zostają: bez „(2)” i pełniejsza nazwa z pary":
        "Fix the names of kept files: no “(2)”, and the fuller name of the pair",
    "Przenieś do Kosza": "Move to Recycle Bin",
    "Co z nim": "Action",
    "Data": "Date",
    "Rozmiar": "Size",
    "Czytam pliki: {} z {}": "Reading files: {} of {}",
    "Porównuję dźwięk: {} z {}": "Comparing audio: {} of {}",
    "nie sprawdzony": "not checked",
    "ten sam": "the same",
    ", nie dało się odczytać: {}": ", unreadable: {}",
    "Zostaje": "Keep",
    "Duble: {}, do Kosza: {}, {:.0f} MB": "Duplicates: {}, to Recycle Bin: {}, {:.0f} MB",
    ", z różnym dźwiękiem: {}": ", with different audio: {}",
    "Nie ma dubli, {}": "No duplicates, {}",
    "Przenieś do Kosza ({})": "Move to Recycle Bin ({})",
    "Nie da się otworzyć: {}": "Cannot open: {}",
    "Przenieść do Kosza {}?\n\nZ każdej grupy zostaje co najmniej jeden plik. Do czasu opróżnienia Kosza można je przywrócić.":
        "Move {} to the Recycle Bin?\n\nAt least one file from each group stays. You can restore them until the Recycle Bin is emptied.",
    "Do Kosza: ": "To Recycle Bin: ",
    "plik właśnie się zapisuje, spróbuj za chwilę": "the file is being saved, try again in a moment",
    "nie ma już pliku, który miał zostać": "the file that was to be kept is gone",
    "{}: nazwa bez zmian ({})": "{}: name unchanged ({})",
    "W Koszu: {}, {:.0f} MB": "In the Recycle Bin: {}, {:.0f} MB",
    ", poprawione nazwy: {}": ", names fixed: {}",
    ", nieudane: {}": ", failed: {}",
    "Nie udało się:\n\n": "Failed:\n\n",
    "Poprawiaj tytuł i wykonawcę w tagach": "Fix the title and artist in tags",
    "Bezpiecznie: nie ruszaj tagów, które już wyglądają dobrze": "Safe mode: leave tags that already look good",
    "Zmieniaj też nazwę pliku na ten tytuł": "Also rename the file to match",
    "Gdy nie ma pewności, rozpoznawaj utwór: AcoustID, potem Shazam (do 15 minut)":
        "When unsure, identify the song: AcoustID, then Shazam (up to 15 minutes)",
    "Dopisuj link i tytuł także do plików, które mają już okładkę": "Add the link and title also to files that already have a cover",
    "Najpierw szukaj oficjalnej okładki (Deezer), a dopiero potem w YouTube": "Look for the official cover (Deezer) first, then YouTube",
    "Tryb wymuszony: wszystkie okładki od nowa, także dobre (tylko na jeden Start)":
        "Forced mode: download all covers again, even good ones (one Start only)",
    "Gdy YouTube odmawia, użyj ciasteczek z Firefoksa (yt-dlp)": "If YouTube refuses, use Firefox cookies (yt-dlp)",
    "Link w pliku nie prowadzi do YouTube ani innego znanego serwisu z muzyką": "The link in the file doesn't point to YouTube or another known music site",
    "naprawione polskie znaki w tagach": "fixed broken Polish letters in the tags",
    "Zamknij program, gdy wszystko się uda": "Close the program when everything succeeds",
    "{}   (puste = sam znajdzie; teraz: {})": "{}   (empty = find automatically; now: {})",
    "nie znaleziono": "not found",
    "Wskaż…": "Browse…",
    "AcoustID: klucz aplikacji": "AcoustID: application key",
    "AcoustID: klucz użytkownika": "AcoustID: user key",
    "Weź klucz": "Get key",
    "Sprawdź klucze": "Check keys",
    "Puste = bez AcoustID": "Empty = no AcoustID",
    "Usuń wpis": "Remove entry",
    "Dodaj wpis": "Add entry",
    "Oznaczone „nic więcej się nie da”: {}": "Marked as “nothing more to do”: {}",
    "Cofnij wszystkie": "Undo all",
    "Kopie oryginalnych okładek: {} ({:.0f} MB)": "Copies of original covers: {} ({:.0f} MB)",
    "Usuń kopie": "Delete copies",
    "Zapisz": "Save",
    "Otwórz log": "Open log",
    "Znowu szukać dla {} oznaczonych jako załatwione?\n\nPrzy następnym Starcie program sprawdzi je od nowa.":
        "Search again for {} marked as done?\n\nThe program will check them again on the next Start.",
    "Nie udało się zapisać:\n{}": "Could not save:\n{}",
    "Oznaczone „nic więcej się nie da”: 0": "Marked as “nothing more to do”: 0",
    "Usunąć kopie oryginalnych okładek?\n\nOkładki w plikach zostają, ale nie da się już wrócić do starych.":
        "Delete copies of the original covers?\n\nCovers in your files stay, but you will not be able to go back to the old ones.",
    "Kopie oryginalnych okładek: 0": "Copies of original covers: 0",
    "Log jest jeszcze pusty, pojawi się po pierwszym Starcie.": "The log is still empty, it will appear after the first Start.",
    "Wklej klucz aplikacji": "Paste the application key",
    "Pytam AcoustID…": "Asking AcoustID…",
    "Klucze działają": "The keys work",
    "Klucz aplikacji działa. Od 1 stycznia potrzebny będzie też klucz użytkownika":
        "The application key works. A user key will also be required from 1 January",
    "Wskaż {}": "Locate {}",
    "Programy": "Programs",
    "Prawy klik: dodany": "Right-click menu: added",
    "Prawy klik: nie dodany": "Right-click menu: not added",
    "Prawy klik: wskazuje inny plik": "Right-click menu: points to another file",
    "Nie udało się usunąć wpisu:\n{}": "Could not remove the entry:\n{}",
    "Nie ma takiego pliku:\n{}": "No such file:\n{}",
    "To: ": "This is: ",
    "{} z {}": "{} of {}",
    "pasuje, ": "matches, ",
    "wersja {}": "version {}",
    "Do Kosza": "Remove",
    "jest": "yes",
    "sprawdzone: {}": "checked: {}",
    "Język:": "Language:",
    "Wygląd:": "Theme:",
    "Tekst:": "Text size:",
    "normalny": "normal",
    "większy": "larger",
    "duży": "large",
    "bardzo duży": "extra large",
    "Rozmiar tekstu zmieni się po ponownym uruchomieniu programu.": "The text size will change after you restart the program.",
    "jak w Windowsie": "same as Windows",
    "jasny": "light",
    "ciemny": "dark",
    "Okładki": "Covers",
    "Lista": "List",
    "Wszystkie {}": "All {}",
    "Do wyboru {}": "To pick {}",
    "Bez okładki {}": "No cover {}",
    "Gotowe {}": "Done {}",
    "Błędy {}": "Errors {}",
    "Start": "Start",
    "Upuść tu muzykę": "Drop your music here",
    "Pliki MP3 i FLAC albo całe foldery. Nic nie ruszy, dopóki nie klikniesz Start.":
        "MP3 and FLAC files, or whole folders. Nothing runs until you click Start.",
    "Tu nic nie ma": "Nothing here",
    " Sprawdzam okładki: {}%": " Checking covers: {}%",
}


def tr(text, *args):
    """Tekst w wybranym języku. Kluczem jest polski, a {} to miejsca na wartości."""
    t = EN.get(text, text) if LANG["code"] == "en" else text
    return t.format(*args) if args else t


def system_lang():
    try:
        import ctypes
        return "pl" if ctypes.windll.kernel32.GetUserDefaultUILanguage() & 0x3FF == 0x15 else "en"
    except (AttributeError, OSError):
        return "pl" if (os.environ.get("LANG") or "").startswith("pl") else "en"


def appdata_dir():
    base = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "nyorbee")
    d = os.path.join(base, APP_NAME)
    if not os.path.isdir(d):
        os.makedirs(d, exist_ok=True)
        for name in ("settings.json", "pominiete.json"):     # klucze, ustawienia i pominięte spod starej nazwy
            try:
                shutil.copy2(os.path.join(base, OLD_NAME, name), os.path.join(d, name))
            except OSError:
                pass
    return d


def load_settings():
    s = {"titles": True, "shazam": True, "rename": False, "fill": False,
         "official": True, "upgrade": False, "safe": True, "close_ok": False, "acoustid": "", "acoustid_user": "", "ytdlp": "", "ffmpeg": "", "lang": "", "theme": "auto", "view": "list", "text": 115, "look": 3, "cookies": False}
    try:
        with open(os.path.join(appdata_dir(), "settings.json"), encoding="utf-8") as f:
            data = json.load(f)
        s.update({k: v for k, v in data.items() if k in s and isinstance(v, type(s[k]))})
        if data.get("look") != 3:                    # powrót do pierwotnego wyglądu: raz, potem liczy się wybór z ustawień
            s["theme"], s["view"] = "dark", "list"
        if "cookies" not in data:                    # kto używał programu wcześniej, ten ma jak dotąd
            s["cookies"] = True
        s["lang"] = s["lang"] or "pl"                # ustawienia sprzed wersji angielskiej
    except (OSError, ValueError, AttributeError):
        pass
    if s["lang"] not in dict(LANGS):
        s["lang"] = system_lang()
    LANG["code"] = s["lang"]
    s["replace"] = False                             # tryb wymuszony: tylko na jeden Start, nigdy nie jest zapisywany
    return s


def save_settings(s):
    s = {k: v for k, v in s.items() if k != "replace"}
    try:
        path = os.path.join(appdata_dir(), "settings.json")
        with open(path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(s, f, ensure_ascii=False, indent=2)
        os.replace(path + ".tmp", path)
    except OSError:
        pass


class History:
    """Nazwa i tagi sprzed zmian, żeby dało się je przywrócić. Każda zmiana to jeden dopisany wiersz."""
    lock = threading.Lock()

    def __init__(self):
        self.path = os.path.join(appdata_dir(), "historia.jsonl")
        self.items = {}
        try:
            with open(self.path, encoding="utf-8") as f:
                for line in f:
                    try:
                        self.apply(json.loads(line))
                    except (ValueError, KeyError, TypeError, AttributeError):
                        pass                             # np. urwany ostatni wiersz
        except OSError:
            pass

    @staticmethod
    def key(path):
        return os.path.normcase(os.path.abspath(path))

    def apply(self, d):
        first = self.items.pop(self.key(d["from"]), None)
        if d.get("old") is not None:
            self.items[self.key(d["path"])] = first or d["old"]      # zawsze stan sprzed pierwszej zmiany

    def write(self, d):
        with self.lock:
            self.apply(d)
            try:
                with open(self.path, "a", encoding="utf-8") as f:
                    f.write(json.dumps(d, ensure_ascii=False) + "\n")
            except OSError:
                pass

    def add(self, before, after, tags):
        self.write({"from": before, "path": after, "old": {
            "name": os.path.basename(before), "title": tags.get("title") or "", "artist": tags.get("artist") or ""}})

    def forget(self, path):
        self.write({"from": path, "path": path, "old": None})

    def get(self, path):
        return self.items.get(self.key(path))


class OldCovers:
    """Oryginalne okładki: zanim program pierwszy raz podmieni albo usunie obrazek, odkłada go tutaj. Późniejsze zmiany go nie nadpisują."""
    LIMIT = 1_500_000_000

    def __init__(self):
        self.dir, self.lock, self.items = os.path.join(appdata_dir(), "okladki"), threading.RLock(), {}
        self.index = os.path.join(self.dir, "lista.jsonl")
        os.makedirs(self.dir, exist_ok=True)
        try:
            with open(self.index, encoding="utf-8") as f:
                for line in f:
                    try:
                        d = json.loads(line)
                        self.apply(d["path"], d["img"])
                    except (ValueError, KeyError, TypeError, AttributeError):
                        pass
        except OSError:
            pass
        self.prune()

    def apply(self, path, img):
        if img:
            self.items[History.key(path)] = img
        else:
            self.items.pop(History.key(path), None)

    def write(self, path, img):
        self.apply(path, img)
        try:
            with open(self.index, "a", encoding="utf-8") as f:
                f.write(json.dumps({"path": path, "img": img}, ensure_ascii=False) + "\n")
        except OSError:
            pass

    def remove(self, img):
        try:
            os.remove(os.path.join(self.dir, img))
        except OSError:
            pass

    def prune(self):
        """Usuwa obrazki, których nikt już nie używa, a gdy uzbiera się za dużo, to także najstarsze."""
        used, files = set(self.items.values()), []
        for e in os.scandir(self.dir):
            if not e.name.endswith(".jpg"):
                continue
            if e.name in used:
                files.append((e.stat().st_mtime, e.stat().st_size, e.name))
            else:
                self.remove(e.name)
        total = sum(f[1] for f in files)
        for _t, size, name in sorted(files):
            if total <= self.LIMIT:
                break
            self.remove(name)
            total -= size

    def size(self):
        return sum(e.stat().st_size for e in os.scandir(self.dir) if e.name.endswith(".jpg"))

    def add(self, path, tmp):
        name = uuid.uuid4().hex + ".jpg"
        with self.lock:
            if self.get(path):                           # oryginał już jest, ta okładka to któraś z kolei
                try:
                    os.remove(tmp)
                except OSError:
                    pass
                return
            try:
                os.replace(tmp, os.path.join(self.dir, name))
            except OSError:
                return
            self.write(path, name)

    def get(self, path):
        img = self.items.get(History.key(path))
        full = img and os.path.join(self.dir, img)
        return full if full and os.path.isfile(full) else None

    def moved(self, old, new):
        with self.lock:
            img = self.items.get(History.key(old))
            if img and History.key(old) != History.key(new):
                self.write(old, None)
                self.write(new, img)

    def clear(self):
        with self.lock:
            for img in self.items.values():
                self.remove(img)
            self.items = {}
            try:
                os.remove(self.index)
            except OSError:
                pass


class Log:
    """Zwykły plik tekstowy: co program zrobił z każdym plikiem. Przy skrypcie, a po zbudowaniu exe w AppData."""
    LIMIT = 5_000_000

    def __init__(self):
        here = appdata_dir() if globals().get("__compiled__") else os.path.dirname(os.path.abspath(__file__))
        self.path, self.lock = os.path.join(here, "coverme.log"), threading.Lock()

    def write(self, *parts):
        line = time.strftime("%Y-%m-%d %H:%M:%S") + " | " + " | ".join(" ".join(str(x).split()) for x in parts if x) + "\n"
        with self.lock:
            try:
                if os.path.exists(self.path) and os.path.getsize(self.path) > self.LIMIT:
                    os.replace(self.path, self.path + ".stary")
                with open(self.path, "a", encoding="utf-8") as f:
                    f.write(line)
            except OSError:
                pass

    def result(self, path, res):
        name = {"done": tr("ZROBIONE"), "has": tr("BEZ ZMIAN"), "choose": tr("DO WYBORU"), "error": tr("BŁĄD"), "stopped": tr("ZATRZYMANE")}
        new = res.get("path") or path
        self.write(name.get(res["state"], res["state"]), path, tr("nazwa: ") + os.path.basename(new) if new != path else "",
                   res.get("log", ""), "; ".join((res.get("how") or "").splitlines()))


class Skipped:
    """Pliki oznaczone „nic więcej się nie da”, zapamiętane po folderze i nazwie.
    Lista leży obok ustawień, w samych plikach nic nie zapisuje."""

    def __init__(self):
        self.path = os.path.join(appdata_dir(), "pominiete.json")
        try:
            with open(self.path, encoding="utf-8") as f:
                data = json.load(f)
            self.files = {self.key(p) for p in data if isinstance(p, str)} if isinstance(data, list) else set()
        except (OSError, ValueError):
            self.files = set()

    @staticmethod
    def key(path):
        return os.path.normcase(os.path.abspath(path))

    def has(self, path):
        return self.key(path) in self.files

    def change(self, paths, on):
        keys = {self.key(p) for p in paths}
        self.store(self.files | keys if on else self.files - keys)

    def moved(self, old, new):
        """Zmiana nazwy w programie nie gubi oznaczenia."""
        if self.has(old):
            try:
                self.store((self.files - {self.key(old)}) | {self.key(new)})
            except OSError:
                pass

    def clear(self):
        self.store(set())

    def store(self, files):
        with open(self.path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(sorted(files), f, ensure_ascii=False, indent=1)
        os.replace(self.path + ".tmp", self.path)
        self.files = files


def _process_image_path(pid):
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.windll.kernel32
        k32.OpenProcess.restype = wintypes.HANDLE
        k32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        k32.QueryFullProcessImageNameW.argtypes = [wintypes.HANDLE, wintypes.DWORD,
                                                   wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD)]
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
        h = k32.OpenProcess(0x1000, False, pid)
        if not h:
            return None
        try:
            buf = ctypes.create_unicode_buffer(32768)
            size = wintypes.DWORD(32768)
            if k32.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(size)):
                return buf.value
        finally:
            k32.CloseHandle(h)
    except Exception:
        pass
    return None


def find_own_exe():
    """Ścieżka do CoverMe.exe (onefile z Nuitki) albo None, gdy uruchomione jako .py."""
    compiled = globals().get("__compiled__")
    if compiled is None:
        return None
    candidates = []
    pid = os.environ.get("NUITKA_ONEFILE_PARENT", "")
    if WIN and pid.isdigit():
        candidates.append(_process_image_path(int(pid)))
    argv0 = getattr(compiled, "original_argv0", None) or sys.argv[0]
    candidates += [os.path.abspath(argv0), os.path.abspath(argv0) + ".exe"]
    for c in candidates:
        if c and c.lower().endswith(".exe") and os.path.isfile(c):
            return c
    return None


def own_command():
    """(początek komendy, plik ikony) do wpisu w menu prawego kliku."""
    exe = find_own_exe()
    if exe:
        return f'"{exe}"', exe
    py = sys.executable
    pyw = os.path.join(os.path.dirname(py), "pythonw.exe")
    return f'"{pyw if os.path.isfile(pyw) else py}" "{os.path.abspath(__file__)}"', resource_path("coverme.ico")


MUSIC = (".mp3", ".flac")


def is_flac(path):
    return path.lower().endswith(".flac")


def plain_text(s):
    """Do szukania i skakania po literach: małe litery, bez ogonków."""
    s = unicodedata.normalize("NFKD", s.casefold().replace("ł", "l").replace("ø", "o"))
    return "".join(c for c in s if not unicodedata.combining(c))


def plural(n, one, few, many):
    if LANG["code"] == "en":                         # wszędzie chodzi o pliki
        return f"{n} file" if n == 1 else f"{n} files"
    if n == 1:
        return f"{n} {one}"
    if n % 10 in (2, 3, 4) and n % 100 not in (12, 13, 14):
        return f"{n} {few}"
    return f"{n} {many}"


def fmt_time(sec):
    if not sec:
        return "?"
    sec = int(round(sec))
    h, m, s = sec // 3600, sec % 3600 // 60, sec % 60
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def collect_mp3(paths, exts=(".mp3",)):
    out = []
    for p in paths:
        p = p.strip().strip('"')
        if not p:
            continue
        if len(p) == 2 and p[1] == ":":
            p += "\\"
        p = os.path.abspath(p)
        if os.path.isdir(p):
            for root, dirs, files in os.walk(p):
                dirs.sort(key=str.casefold)
                out += [os.path.join(root, f) for f in sorted(files, key=str.casefold)
                        if f.lower().endswith(exts) and not f.startswith(".coverme-")]
        elif p.lower().endswith(exts) and os.path.isfile(p):
            out.append(p)
    return out


# ------------------------------------------------------------------ duble

def base_name(path):
    """Nazwa bez .mp3 i bez „ (2)” na końcu."""
    return re.sub(r" \(\d{1,2}\)$", "", os.path.splitext(os.path.basename(path))[0])


def find_duplicates(files):
    """files: [{'path', 'vid', 'duration', ...}]. Dubel = ten sam folder i albo ten sam film (różnica do 5 s),
    albo ta sama nazwa bez „(2)” (różnica do 2 s). Zwraca listę grup."""
    buckets = {}
    for i, f in enumerate(files):
        folder = os.path.normcase(os.path.dirname(f["path"]))
        if f["vid"]:
            buckets.setdefault((folder, "id", f["vid"]), []).append(i)
        name = norm(base_name(f["path"]))
        if name:
            buckets.setdefault((folder, "name", name), []).append(i)
        short = cut(base_name(f["path"]))
        if len(short) >= 8:
            buckets.setdefault((folder, "cut", short), []).append(i)
    groups, group_of = {}, {}
    for (_folder, kind, _key), ids in buckets.items():
        limit = 5 if kind == "id" else 2
        for n, i in enumerate(ids):
            for j in ids[n + 1:]:
                a, b = files[i]["duration"], files[j]["duration"]
                if not a or not b or abs(a - b) > limit:
                    continue
                gi, gj = group_of.setdefault(i, i), group_of.setdefault(j, j)
                groups.setdefault(gi, {i})
                groups.setdefault(gj, {j})
                if gi != gj:
                    for x in groups[gj]:
                        group_of[x] = gi
                    groups[gi] |= groups.pop(gj)
    out = [[files[i] for i in sorted(g)] for g in groups.values() if len(g) > 1]
    return sorted(out, key=lambda g: g[0]["path"].casefold())


def sound_likeness(a, b, span=100):
    """Jaka część bitów odcisków się różni przy najlepszym przesunięciu (do ok. 12 s): 0 = to samo, 0,5 = zupełnie co innego."""
    best = 1.0
    x, y = int.from_bytes(a, "little"), int.from_bytes(b, "little")
    na, nb = len(a) // 4, len(b) // 4
    for k in range(-span, span + 1):
        n = min(na - k, nb) if k >= 0 else min(na, nb + k)
        if n < 80:
            continue
        mask = (1 << 32 * n) - 1
        diff = ((x >> 32 * k if k >= 0 else x) ^ (y if k >= 0 else y >> -32 * k)) & mask
        best = min(best, diff.bit_count() / (32 * n))
    return best


def sound_groups(group, prints, limit=0.1):
    """Dzieli grupę na zestawy tego samego nagrania. Bez odcisku plik trafia do własnego zestawu, żeby nic nie zginęło."""
    sets = []
    for f in group:
        fp = prints.get(f["path"])
        home = next((q for q in sets if fp and prints.get(q[0]["path"])
                     and sound_likeness(fp, prints[q[0]["path"]]) <= limit), None)
        if home is None:
            sets.append([f])
        else:
            home.append(f)
    return sets


def best_copy(group, prefer):
    """Którą kopię zostawić: 'quality' = najwyższe kb/s, 'small' = najmniejszy plik."""
    numbered = [base_name(f["path"]) + ".mp3" != os.path.basename(f["path"]) for f in group]
    if prefer == "small":
        return min(range(len(group)), key=lambda i: (group[i]["size"], numbered[i]))
    return min(range(len(group)), key=lambda i: (-group[i]["kbps"], group[i]["size"], numbered[i]))


def full_name(f, group):
    """Najpełniejsza nazwa wśród kopii o tych samych literach a-z i cyfrach, bez „(2)”:
    „CBooL Wonderland” + „C-BooL - Wonderland” -> „C-BooL - Wonderland”."""
    own = base_name(f["path"])
    names = [own] + [n for n in (base_name(x["path"]) for x in group) if cut(n) == cut(own) and len(cut(own)) >= 8]
    best = max(names, key=len)
    fixed = html.unescape(best)                      # „&quot;” w nazwie to po prostu cudzysłów
    return file_name(fixed) if fixed != best else best


def to_trash(path):
    """Do Kosza Windows (gdy Kosza nie ma, np. na dysku sieciowym, Windows sam ostrzega przed trwałym usunięciem)."""
    import ctypes
    from ctypes import wintypes

    class Op(ctypes.Structure):
        _fields_ = [("hwnd", wintypes.HWND), ("wFunc", wintypes.UINT), ("pFrom", ctypes.c_void_p),
                    ("pTo", ctypes.c_void_p), ("fFlags", wintypes.WORD), ("aborted", wintypes.BOOL),
                    ("maps", ctypes.c_void_p), ("title", ctypes.c_void_p)]
    buf = ctypes.create_unicode_buffer(os.path.abspath(path) + "\0")     # lista kończy się dwoma zerami
    # ALLOWUNDO | NOCONFIRMATION | SILENT | NOERRORUI | WANTNUKEWARNING
    op = Op(None, 3, ctypes.addressof(buf), None, 0x40 | 0x10 | 0x4 | 0x400 | 0x4000, False, None, None)
    code = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
    if code or op.aborted or os.path.exists(path):
        raise OSError(tr("Windows nie przeniósł pliku do Kosza (kod {})", code))


# ------------------------------------------------------------------ menu prawego kliku

MENU = (
    (r"Software\Classes\SystemFileAssociations\.mp3\shell\CoverMe", "Dociągnij okładkę", "%1"),
    (r"Software\Classes\SystemFileAssociations\.flac\shell\CoverMe", "Dociągnij okładkę", "%1"),
    (r"Software\Classes\Directory\shell\CoverMe", "Dociągnij okładki do muzyki w folderze", "%1"),
    (r"Software\Classes\Directory\Background\shell\CoverMe", "Dociągnij okładki do muzyki w tym folderze", "%V"),
)


def old_menu_keys():
    return [key.replace("\\" + APP_NAME, "\\" + OLD_NAME) for key, _label, _arg in MENU]


def menu_migrate():
    """Kto miał wpis pod starą nazwą, dostaje nowy, a stary znika."""
    if not WIN:
        return
    import winreg
    for key in old_menu_keys():
        try:
            winreg.CloseKey(winreg.OpenKey(winreg.HKEY_CURRENT_USER, key))
        except OSError:
            continue
        try:
            menu_install()
        except OSError:
            pass
        return


def menu_state():
    """'ok' – wpis wskazuje na ten program, 'other' – na inny plik, 'none' – brak."""
    if not WIN:
        return "none"
    import winreg
    cmd, _ = own_command()
    found = []
    for key, _label, arg in MENU:
        try:
            found.append(winreg.QueryValue(winreg.HKEY_CURRENT_USER, key + r"\command") == f'{cmd} "{arg}"')
        except OSError:
            found.append(None)
    if all(found):
        return "ok"
    return "none" if all(f is None for f in found) else "other"


def shell_changed():
    try:
        import ctypes
        ctypes.windll.shell32.SHChangeNotify(0x08000000, 0, None, None)   # SHCNE_ASSOCCHANGED
    except Exception:
        pass


def menu_install():
    import winreg
    cmd, icon = own_command()
    for key, label, _arg in MENU:
        arg = _arg
        with winreg.CreateKey(winreg.HKEY_CURRENT_USER, key) as k:
            winreg.SetValueEx(k, "", 0, winreg.REG_SZ, tr(label))
            winreg.SetValueEx(k, "Icon", 0, winreg.REG_SZ, icon)
            if "%1" == _arg and "FileAssoc" in key:                  # bez tego Windows chowa wpis powyżej 15 plików
                winreg.SetValueEx(k, "MultiSelectModel", 0, winreg.REG_SZ, "Player")
        with winreg.CreateKey(winreg.HKEY_CURRENT_USER, key + r"\command") as k:
            winreg.SetValueEx(k, "", 0, winreg.REG_SZ, f'{cmd} "{arg}"')
    delete_keys(old_menu_keys())
    shell_changed()


def delete_keys(keys):
    import winreg
    for key in keys:
        for sub in (key + r"\command", key):
            try:
                winreg.DeleteKey(winreg.HKEY_CURRENT_USER, sub)
            except FileNotFoundError:
                pass


def menu_remove():
    delete_keys([key for key, _label, _arg in MENU] + old_menu_keys())
    shell_changed()


# ------------------------------------------------------------------ jedno okno na wszystkie pliki

def open_server():
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    if WIN:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
    try:
        s.bind(("127.0.0.1", PORT))
        s.listen(128)
        return s
    except OSError:
        s.close()
        return None


def send_to_running(paths):
    try:
        with socket.create_connection(("127.0.0.1", PORT), timeout=5) as c:
            c.settimeout(5)
            c.sendall(HELLO + json.dumps(paths).encode("utf-8") + b"\n")
            return c.recv(16).startswith(b"OK")
    except OSError:
        return False


def serve(sock, on_paths):
    while True:
        try:
            c, _ = sock.accept()
        except OSError:
            return
        try:
            with c:
                c.settimeout(3)
                with c.makefile("rb") as f:
                    if f.readline(64) != HELLO:
                        continue
                    data = json.loads(f.readline(4_000_000).decode("utf-8"))
                if isinstance(data, list):
                    on_paths([p for p in data if isinstance(p, str)])
                    c.sendall(b"OK")
        except (OSError, ValueError):
            pass


# ------------------------------------------------------------------ dopasowanie tytułów

ID_RE = r"[0-9A-Za-z_-]{11}"


def youtube_id(url):
    try:
        u = urllib.parse.urlparse((url or "").strip())
    except ValueError:
        return None
    host = (u.hostname or "").lower()
    vid = None
    if host == "youtu.be":
        vid = u.path.strip("/").split("/")[0]
    elif host == "youtube.com" or host.endswith(".youtube.com"):
        vid = urllib.parse.parse_qs(u.query).get("v", [None])[0]
        if not vid:
            m = re.match(r"/(?:shorts|live|embed|v)/([^/]+)", u.path)
            vid = m.group(1) if m else None
    return vid if vid and re.fullmatch(ID_RE, vid) else None


MUSIC_SITES = ("youtube.com", "youtu.be", "soundcloud.com", "bandcamp.com", "mixcloud.com", "vimeo.com", "audiomack.com", "dailymotion.com")


def music_site(url):
    """Czy link prowadzi do znanego serwisu. Link w tagu mógł wpisać ktokolwiek, więc yt-dlp nie dostaje dowolnego adresu."""
    try:
        u = urllib.parse.urlparse((url or "").strip())
        host = (u.hostname or "").lower()
    except ValueError:
        return False
    return u.scheme in ("http", "https") and any(host == d or host.endswith("." + d) for d in MUSIC_SITES)


def norm(s):
    s = (s or "").replace("⧸", "/").replace("⧹", "\\")
    s = unicodedata.normalize("NFKC", s).casefold()
    return " ".join(re.sub(r"[\W_]+", " ", s).split())


def cut(s):
    """Tytuł po „wycięciu” wszystkiego poza a-z i cyframi: „C-BooL – Reggaetón” -> „cboolreggaetn”.
    Pozwala dopasować pliki, z których nazw ktoś kiedyś usunął znaki specjalne i polskie litery."""
    return re.sub(r"[^a-z0-9]", "", (s or "").casefold())


def similarity(a, b):
    ca, cb = cut(a), cut(b)
    if ca == cb and len(ca) >= 8:
        return 1.0
    plain = 0.0
    if len(ca) >= 8 and re.fullmatch(r"[A-Za-z0-9 _-]+", a or ""):
        plain = difflib.SequenceMatcher(None, ca, cb, autojunk=False).ratio()
    a, b = norm(a), norm(b)
    if not a or not b:
        return 0.0
    if a == b:
        return 1.0
    return max(plain, difflib.SequenceMatcher(None, a, b, autojunk=False).ratio(),
               difflib.SequenceMatcher(None, " ".join(sorted(a.split())),
                                       " ".join(sorted(b.split())), autojunk=False).ratio())


def song_name(song):
    return f"{song['artist']} - {song['title']}" if song["artist"] else song["title"]


def song_matches(song, title, channel=""):
    """Czy film to ten utwór: wszystkie słowa tytułu i choć jeden wykonawca."""
    video = set(norm(f"{title} {channel}").split())
    name = set(norm(re.sub(r"[(\[].*?[)\]]", " ", song["title"]) or song["title"]).split()) \
        or set(norm(song["title"]).split())
    artists = [set(norm(a).split()) for a in re.split(r",|&| feat\.? | x ", song["artist"], flags=re.I)]
    artists = [a for a in artists if a]
    return bool(name) and name <= video and (not artists or any(a <= video for a in artists))


VARIANTS = {"live", "cover", "karaoke", "remix", "instrumental", "nightcore", "slowed", "sped", "reverb", "acoustic",
            "akustycznie", "tutorial", "reaction", "8d", "mashup", "bootleg", "koncert", "medley", "loop", "hour"}


def fold(s):
    """Jak norm, ale też bez ogonków i akcentów: „Mydełko” = „Mydelko”. Cyrylica zostaje."""
    s = unicodedata.normalize("NFKD", (s or "").replace("ł", "l").replace("Ł", "L").replace("ø", "o").replace("Ø", "O"))
    s = re.sub(r"[’'‘`´ʻ]", "", "".join(c for c in s if not unicodedata.combining(c)))
    return norm(s)


GROUP = re.compile(r"[(\[{]([^()\[\]{}]*)[)\]}]")
VERSION = {"remix", "rmx", "mix", "edit", "bootleg", "mashup", "live", "cover", "acoustic", "akustycznie", "karaoke",
           "instrumental", "nightcore", "slowed", "sped", "reverb", "flip", "rework", "remake", "vip", "dub", "8d",
           "orchestra", "unplugged", "hardstyle", "refix", "koncert", "medley", "version", "wersja"}
SAME_VERSION = {"original", "radio", "album", "single", "video", "extended", "full", "official", "short", "long", "main",
                "clean", "explicit", "dirty", "uncut", "mix", "edit", "version", "wersja", "club", "new", "the", "hd", "hq"}


def split_version(title):
    """(tytuł bez nawiasów, słowa wersji). „Hit (Kowalski Remix)” -> („Hit”, {kowalski, remix}),
    a „Original Mix”, „Radio Edit” czy „Official Video” to dalej ten sam utwór: puste słowa."""
    title = (title or "").replace("⧸", "/").replace("｜", "|").replace("：", ":")
    ver = set()
    for g in GROUP.findall(title):
        w = set(fold(g).split())
        if w & VERSION and not w <= SAME_VERSION and not re.match(r"(feat|ft|prod|with)\b", fold(g)):
            ver |= w - {"the", "official", "video", "audio", "music", "by", "and"}
    base = GROUP.sub(" ", title)
    base = re.sub(r"(?i)\s(feat|ft|featuring|prod)\b\.?.*", " ", base.split("|")[0])
    base = re.sub(r"(?i)\b(official\s+)?(music\s+|lyrics?\s+)?(video(\s*clip)?|audio|visuali[sz]er|teledysk)\b(?=[\W_]*(hd|hq|4k)?[\W_]*$)"
                  r"|\b(official|lyrics?|hd|hq|4k|720p|1080p)[\W_]*$", " ", base)
    base = " ".join(base.split()).strip(" -–—,")
    tail = re.search(r"\s[-–—]\s(.+)$", base)           # „Hit - Kowalski Remix”
    if tail and set(fold(tail[1]).split()) & (VERSION - {"cover", "live"}) and len(tail[1].split()) <= 6:
        w = set(fold(tail[1]).split())
        if not w <= SAME_VERSION:
            ver |= w
        base = base[:tail.start()]
    return base, ver


def plain_title(title):
    """„Artysta - Hit (Official Video)” -> „Artysta - Hit”; remiksów i innych wersji nie rusza."""
    base, ver = split_version(title)
    return title if ver or not base else base


def other_version(name, title):
    """Słowa wersji z tytułu, których nie ma w nazwie pliku, albo odwrotnie: „Hit” kontra „Hit (Kowalski Remix)”.
    Porównuje po samych a-z0-9, bo nazwy bywają pocięte."""
    have, want = cut(fold(name)), cut(fold(title))
    missing = {w for w in split_version(title)[1] if cut(w) and cut(w) not in have and w not in SAME_VERSION}
    missing |= {w for w in split_version(name)[1] if cut(w) and cut(w) not in want and w not in SAME_VERSION}
    words = set(fold(name).split()) & VARIANTS - {"cover", "live", "loop", "hour"}      # pocięta nazwa nie ma nawiasów
    return missing | {w for w in words if w not in want}


def name_says_other(name, song):
    """Czy nazwa pliku mówi coś innego niż rozpoznany utwór. „Opera Amsterdam” rozpoznane jako „Lost Control” to pomyłka,
    ale „118474325default” nic nie mówi, więc wierzymy rozpoznaniu."""
    words = [w for w in fold(re.sub(r"[_\d]+", " ", name)).split() if len(w) >= 3]
    junk = {"track", "default", "audio", "unknown", "artist", "nagranie", "utwor", "download", "adv", "mus", "int", "mp3"}
    if not [w for w in words if w not in junk]:
        return False
    mine = cut(fold(name)) or fold(name)
    title = [w for w in fold(split_version(song["title"])[0]).split() if len(w) >= 3] or fold(song["title"]).split()
    hits = sum((cut(w) or w) in mine for w in title)
    return hits * 2 < len(title)


def split_artists(text):
    parts = re.split(r"\s*(?:,|;|/|\+|&|\band\b|\bfeat\b\.?|\bft\b\.?|\bfeaturing\b|\bvs\b\.?|\bx\b|\bi\b|\boraz\b|\bwith\b)\s*",
                     text or "", flags=re.I)
    return {fold(p) for p in parts + [text or ""] if fold(p)}


def swapped(name):
    """„Blurred Lines - Postmodern Jukebox” -> („Postmodern Jukebox”, „Blurred Lines”), gdy nazwa jest prosta. Przy „Maneater - Hall & Oates
    - Pomplamoose” albo „… - The Police (Postmodern Jukebox Live…)” nie wiadomo, kto gra, więc None."""
    m = re.match(r"(.+?)\s+[-–—]\s+(.+)", tidy_name(name or ""))
    if not m or re.search(r"\s[-–—]\s", m[2]) or any(
            len(fold(g).split()) > 2 and not re.match(r"(feat|ft|from|with)\b", fold(g))
            and set(fold(g).split()) & (VERSION | {"style", "jukebox", "album"}) for g in GROUP.findall(m[2])):
        return None
    artist = " ".join(re.sub(r"\s*[:：]\s.*?(?=\s(?:feat|ft)\b|$)", " ", GROUP.sub(" ", m[2])).split())
    return (artist, strip_junk(m[1])) if artist else None


def song_guesses(song, title, channel, tags, name):
    """Możliwe pary (wykonawca, tytuł) do zapytania o oficjalną okładkę, od najpewniejszej."""
    out = []

    def add(artist, t):
        base, ver = split_version(t)
        artist = " ".join(GROUP.sub(" ", artist or "").split()).strip(" -–—")
        if artist and base and fold(artist) not in GENERIC and not any(
                (fold(artist), fold(base), ver) == (fold(a), fold(b), v) for a, b, v in out):
            out.append((artist, base, ver))
    if song:
        add(song["artist"], song["title"])
    for full, who in ((title, channel_artist(channel)), (tidy_name(tags.get("title") or ""), tags.get("artist")),
                      (tidy_name(name), "")):
        if not full:
            continue
        full = full.replace("｜", "|")
        m = re.match(r"(.+?)\s+[-–—]\s+(.+)", full) or re.match(r"(.+?)\s*[-–—:]\s+(.+)", full)
        if m:
            add(m[1], m[2])
        elif who:
            add(who, full)
    out = out[:3]
    back = swapped(title or name)
    if back and not song:                                # na końcu odwrotna kolejność; i tak musi się zgodzić z Deezerem
        add(re.split(r"\s(?:feat|ft)\b", back[0], flags=re.I)[0], back[1])
    return out


COMPILATION = re.compile(r"\b(hits?|best of|greatest|vol(ume)?|compilation|collection|party|top \d+|now thats?|summer|winter|"
                         r"ibiza|workout|fitness|anthems?|classics|essentials?|dj|mixed by|megamix|karaoke|tribute|"
                         r"przeboje|hity|skladanka|impreza|biesiada|(19|20)\d\d|\d0s|various)\b")


def foreign_words(title, text):
    """Słowa z dopisków w tytule, których nie ma w nazwie ani tagach pliku: „(with The Royal Philharmonic…)”, „(Remastered 2009)”."""
    tail = " ".join(GROUP.findall(title)) + " " + " ".join(re.findall(r"\s[-–—]\s(.+)$", title))
    return set(fold(tail).split()) - set(fold(text).split()) - SAME_VERSION


def other_edition(title, name):
    """Dopiski wydania z tagu, których nie ma w nazwie pliku: „Paranoid (Remastered 2009)”. Feat. się nie liczy."""
    return [g for g in GROUP.findall(title or "") if (not re.match(r"(feat|ft|with|prod)\b", fold(g)) or "orchestra" in fold(g))
            and fold(g) and not set(fold(g).split()) & set(fold(name).split())]


def plain_edition(title, name):
    """Tytuł bez dopisków wydania, których nie ma w nazwie pliku."""
    out = title
    for g in other_edition(title, name):
        out = re.sub(r"\s*[(\[{]" + re.escape(g) + r"[)\]}]", "", out)
    return out.strip() or title


def rank_official(tracks, artist, base, ver, dur, text=""):
    """Wyniki Deezera, które na pewno są tym utworem. Najpierw singiel, na końcu składanki."""
    want, mine = fold(base), split_artists(artist)
    out = []
    for i, t in enumerate(tracks):
        try:
            who, title, album = t["artist"]["name"], t["title"], t["album"]
            cover, length = album.get("cover_xl") or "", t.get("duration") or 0
        except (KeyError, TypeError, AttributeError):
            continue
        b, v = split_version(title)
        if fold(b) != want and fold(GROUP.sub(" ", title)) != want and fold(title) != want:
            continue
        if not mine & split_artists(who) or v != ver or "/cover//" in cover or not cover.startswith("https://"):
            continue
        if dur and length and not 0.5 <= dur / length <= 2:
            continue
        name = fold(album.get("title"))
        out.append(((bool(COMPILATION.search(name)) and want not in name, bool(text and foreign_words(title, text)), fold(split_version(album.get("title"))[0]) != want,
                     abs(dur - length) > 12 if dur and length else True, i),
                    {"cover": cover, "album": album.get("title") or "", "album_id": album.get("id"), "artist": who,
                     "title": title}))
    return [o for _k, o in sorted(out, key=lambda x: x[0])]


def rank_for_song(cands, song, dur):
    """Utwór jest już rozpoznany po dźwięku, więc film ma się zgadzać z tytułem i wykonawcą, a długość tylko z grubsza
    (teledyski mają wstępy, SponsorBlock wycina kawałki)."""
    out, words = [], set(norm(song_name(song)).split())
    for i, c in enumerate(cands):
        ok = song_matches(song, c["title"], c["channel"])
        variant = bool((set(norm(c["title"]).split()) & VARIANTS) - words)   # inna wersja niż rozpoznana
        length = c["duration"]
        diff = abs(dur - length) if dur and length else None
        fits = diff is not None and (diff <= 10 or 0.6 * length <= dur <= length)
        c.update(diff=diff, sure=ok and fits and not variant, matches=ok and not variant)
        out.append(((not c["sure"], not ok, variant, diff if diff is not None and ok else 1e9, i), c))
    return [c for _k, c in sorted(out, key=lambda x: x[0])]


def match_hint(c, dur):
    """Krótko, dlaczego ten film pasuje albo nie."""
    diff = c["duration"] - dur if dur and c["duration"] else None
    if diff is None:
        length = tr("długość nieznana")
    elif abs(diff) <= 3:
        length = tr("ta sama długość")
    else:
        length = tr("film o {} dłuższy", fmt_time(diff)) if diff > 0 else tr("film o {} krótszy", fmt_time(-diff))
    return (tr("pasuje, ") if c.get("matches") else tr("inna wersja? ") if c.get("other") else "") + length


def new_tags(old, meta, titles):
    """Co dopisać: link tak jak yt-dlp (purl + comment), a tytuł tylko, gdy to coś poprawia."""
    out = {}
    url = meta["url"]
    if (old.get("purl") or "").strip() != url and youtube_id(old.get("purl")) != (youtube_id(url) or ""):
        out["purl"] = url
    old_id = youtube_id(old.get("purl")) or youtube_id(old.get("comment"))
    other = bool(old_id) and old_id != youtube_id(url)       # wcześniej był wpisany inny film
    if not (old.get("comment") or "").strip() or (other and youtube_id(old.get("comment"))):
        out["comment"] = url
    if not titles:
        return out
    song = meta.get("song")
    if song:
        want = {"title": song["title"], "artist": song["artist"]}
    else:
        title, channel = meta.get("title") or "", channel_artist(meta.get("channel"))
        have = norm(old.get("title"))
        full = norm(f"{title} {channel}")
        # „Hit” przy filmie „Artysta - Hit (Official Video)” jest już lepszym tytułem niż ten z YouTube
        if have and have != norm(title) and cut(old.get("title")) != cut(title) and set(have.split()) <= set(full.split()):
            title = ""
        want = {"title": title, "artist": "" if (old.get("artist") or "").strip() and not other
                and norm(old.get("artist")) not in GENERIC else channel}
    out.update({k: v for k, v in want.items() if v and v != old.get(k)})
    return out


def file_name(title):
    """Nazwa pliku z tytułu, znaki zakazane w Windows zamieniane tak jak robi to yt-dlp."""
    t = title.translate(str.maketrans({'"': "＂", "*": "＊", ":": "：", "<": "＜", ">": "＞", "?": "？",
                                       "|": "｜", "/": "⧸", "\\": "⧹"}))
    t = " ".join(re.sub(r"[\x00-\x1f\x7f]", " ", t).split())[:180].rstrip(". ")
    if re.fullmatch(r"(?i)(con|prn|aux|nul|com\d|lpt\d)(\..*)?", t):
        t = "_" + t
    return t


# zbiorcze kanały YouTube „Release - Topic” itp. to nie wykonawca
GENERIC = {"release", "various artists", "various", "va", "unknown artist", "unknown", "topic", "różni wykonawcy"}


def channel_artist(channel):
    name = re.sub(r"\s+-\s+Topic$", "", channel or "").strip()
    return "" if norm(name) in GENERIC else name


def bare_title(title, artist):
    """Sam tytuł bez wykonawcy („Innervision”), a nie „Wykonawca - Tytuł”."""
    if not title or re.search(r"[-–—|｜:：]\s|\s[-–—|｜:：]|[\"＂]", title):
        return False
    words = set(norm(artist).split())
    return not (words and words <= set(norm(title).split()))


POLISH = set("ąćęłńóśźżĄĆĘŁŃÓŚŹŻ")
SIGNS = re.compile(r"(?<=[^\W\d_])[¹³¿\x9c\x9f\xb1\xb6\xbc]|[\x8c\x8f](?=[^\W\d_])")
INSIDE = re.compile(r"(?<=[^\W\d_])[¹³¿\xb1\xb6\xbc](?=[^\W\d_])|[\x8c\x8f\x9c\x9f]|¯(?=[^\W\d_])|\b[Ss][Ii][êÊ]\b")


def as_bytes(text, code):
    """Bajty, z których powstał tekst źle odczytany w kodowaniu code; znaki sterujące przechodzą bez zmian. None, gdy się nie da."""
    out = bytearray()
    for c in text:
        try:
            out += c.encode(code)
        except UnicodeEncodeError:
            if ord(c) > 255:
                return None
            out.append(ord(c))
    return bytes(out)


def unbroken_utf8(text):
    """„byÄ‡” -> „być”: UTF-8 odczytane jak kodowanie Windowsa. Przypadkiem taki układ bajtów prawie się nie zdarza."""
    if text.isascii():
        return text
    for code in ("cp1250", "cp1252"):
        raw = as_bytes(text, code)
        try:
            new = raw.decode("utf-8") if raw else text
        except UnicodeDecodeError:
            continue
        if new != text and any(c in POLISH for c in new):
            return new
    return text


def from_windows(text):
    """„pocz¹tku” -> „początku”: polskie kodowanie Windowsa odczytane jak zachodnie. „” gdy z innych znaków nie wychodzi polski tekst."""
    raw = as_bytes(text, "cp1252")
    if raw is None:
        return ""
    code = "iso8859_2" if re.search(r"(?<=[^\W\d_])[\xb1\xb6\xbc]", text) else "cp1250"
    new = raw.decode(code, "replace")
    odd = {c for c in new if ord(c) > 127 and c not in "„”“’‘–—…°´"}
    return new if odd and odd <= POLISH else ""


def fix_signs(tags, name):
    """Tagi z naprawionymi polskimi znakami. Znaki, które bywają też w innych językach („señor”, „même”), rusza tylko wtedy,
    gdy poprawione słowo jest w nazwie pliku albo inny tag tego pliku jest na pewno zepsuty."""
    out, windows = dict(tags), {}
    for k in ("title", "artist", "album", "album_artist"):
        old = tags.get(k) or ""
        if old.isascii():
            continue
        new = unbroken_utf8(old)
        if new != old:
            out[k] = new
        elif from_windows(old) not in ("", old):
            windows[k] = from_windows(old)
    # pewne: znak w środku słowa albo co najmniej dwa; samotny na końcu to może być przypis albo „m³”
    sure = any(INSIDE.search(tags[k]) or len(SIGNS.findall(tags[k])) > 1
               or "¿" in tags[k] and "?" not in tags[k] for k in windows)      # hiszpańskie „¿” zawsze domyka „?”
    known = set(re.findall(r"\w+", unicodedata.normalize("NFC", unbroken_utf8(name)).casefold()))
    for k, new in windows.items():
        words = [w for w in re.findall(r"\w+", new.casefold()) if any(c in POLISH and c != "ó" for c in w)]
        if sure or words and all(w in known for w in words):
            out[k] = new
    return out


def tidy_name(name):
    """Nazwa bez numeru ścieżki i podkreśleń: „007_Bon_Jovi_-_Always” -> „Bon Jovi - Always”.
    Liczb z nazw zespołów nie rusza: „2 Unlimited - No Limit”, „50 Cent - In Da Club”, „311 - Amber”."""
    n = unbroken_utf8(html.unescape(name))
    if "_" in n and " " not in n.strip():
        n = n.replace("_", " ")
    elif re.match(r"0\d{1,2}_", n):                     # „19_26 & YUBIK” to zespół, a nie numer
        n = n.replace("_", " ", 1)
    n = " ".join(n.replace("_-_", " - ").split())
    if re.search("[^\\W\\d_]", re.sub(r"^[\d\s._)-]+", "", n)):
        n = re.sub(r"^(0\d{0,2}[\s._)-]+|\d{1,3}\s*[.)]\s*(?=\D)|\d{1,3}\s+-\s+(?=.+\s-\s))", "", n)
        # „15-tytuł”, „15_tytuł”, „15 - tytuł”; zostają „24-7”, „19_26” i zespoły „666 - Amokk”, „311 - Amber”
        n = re.sub(r"^(\d{2,3}[-_–]|[1-3]\d\s+[-–]\s+)(?=[^\W\d_])(?!lecie)", "", n)
        n = re.sub(r"^([^\d\s-][^-]*?)\s*-\s*\d{2}\s*-\s*(?=[^\W\d_])", r"\1 - ", n)      # „Kult-05-Tytuł”
        if name[:3].strip("0123456789")[:1] == "_":          # „026_Queen”
            n = re.sub(r"^\d{1,3}\s+", "", n)
    n = re.sub(r"\s-\s\d{2}\s-\s", " - ", n)                 # „Wykonawca - 01 - Tytuł”
    n = re.sub(r"\s-\s(?:0\d[-._]\s*(?=[^\W\d_])|[1-3]\d[-._]\s*(?=[^\W\d_a-ząćęłńóśźż]))", " - ", n)     # „Wykonawca - 01-Tytuł”
    if re.match(r"\d{1,3}\b", name) and not re.match(r"\d", n):     # rok zostaje, chyba że to nazwa „05 - … [1998]”
        n = re.sub(r"\s*\[(19|20)\d\d\]$", "", n)
    n = re.sub(r"(?i)\b(i|you|he|she|it|we|they|don|can|won|isn|ain|that|let|what)-(ll|m|re|ve|d|s|t)\b", r"\1'\2", n)
    return n.strip(" -–_") or name


def nice_name(name, tags, off=None):
    """Lepsza nazwa dla pliku, który ma już link i tagi, albo „” gdy obecna jest w porządku.
    Wykonawcy z tagu ufa tylko, gdy jest też w nazwie albo w Deezerze, bo często wpisany jest tam kanał YouTube."""
    clean = tidy_name(name)
    left, dash, right = re.sub(r"\s[–—]\s", " - ", clean).partition(" - ")      # długi myślnik też rozdziela
    if dash and left != left.lower() and right != right.lower():
        return clean if clean != name else ""
    title = tidy_name(" ".join((tags.get("title") or "").split()))
    artist = " ".join((tags.get("artist") or "").split()).strip(" -–")
    if not title or name_says_other(clean, {"title": title}):
        return clean if clean != name else ""
    if norm(artist) in GENERIC or not artist:
        artist = off["artist"] if off else ""
        if not artist and " / " in title:
            return title.replace(" / ", " - ", 1)
    if " - " in title or " – " in title:
        return title if fold(title) != fold(name) else ""
    ripped = tags.get("album") and not youtube_id(tags.get("comment"))       # porządnie opisany plik z płyty
    trusted = ripped or cut(fold(artist)) and cut(fold(artist)) in cut(fold(clean)) or (
        off and split_artists(artist) & split_artists(off["artist"]))
    if artist and not trusted and off:
        artist, trusted = off["artist"], True
    if artist and trusted:
        return f"{artist} - {title}" if bare_title(title, artist) or fold(title) == fold(artist) else title
    return clean if clean != name else ""


def suggest_name(name, tags):
    """Propozycja do okienka „Zmień nazwę”: najładniejsza, jaką da się złożyć z nazwy i tagów."""
    return nice_name(name, tags) or tidy_name(name)


JUNK = {"official", "oficjalny", "oficjalna", "video", "videoclip", "clip", "audio", "lyric", "lyrics", "tekst", "teledysk", "visualizer",
        "visualiser", "hd", "hq", "4k", "uhd", "720p", "1080p", "remastered", "upscale", "upscaled", "music", "full", "explicit"}


def strip_junk(title):
    """Tytuł do tagu: bez „(Official Video)”, „[HD]”, „| Official Audio”, ale z remiksem, feat. i resztą nawiasów."""
    def group(m):
        w = set(fold(m[1]).split())
        return m[0] if not w & JUNK or (w & VERSION and not w <= SAME_VERSION | JUNK) else " "
    t = GROUP.sub(group, title or "")
    parts = re.split(r"\s*[|｜]\s*", t)
    t = " | ".join([parts[0].rstrip(" -–—")] + [x for x in parts[1:] if not set(fold(x).split()) & JUNK])
    t = re.sub(r"(?i)[\s\-–—,]+(official\s+((music|lyrics?|hd|hq|4k)\s+)*|((music|lyrics?)\s+)+)"
               r"(video(\s*clip)?|audio|visuali[sz]er)(\s+(hd|hq|4k))*\s*$|\s+(hd|hq|4k|lyrics|teledysk)\s*$", "", t)
    return " ".join(t.split()).strip(" -–—|") or (title or "").strip()


def name_pair(name, tags):
    """(wykonawca, tytuł) z „Wykonawca - Tytuł” albo None. Gdy tag mówi, że wykonawca jest po prawej, zamienia strony."""
    name = tidy_name(name).translate(str.maketrans("＂＊：＜＞？｜⧸⧹", '"*:<>?|/\\'))       # w tagach te znaki są dozwolone
    inner = tidy_name(tags.get("title") or "")
    if len(re.findall(r"\s[-–—]\s", name)) > 1 and cut(fold(inner)) == cut(fold(name)):
        name = inner                                     # „E - Type - Russian lullaby”, a w tagu „E-type - Russian Lullaby”
    m = re.match(r"(.+?)\s+[-–—]\s+(.+)", name)
    if not m or re.match(r"[\[(]", m[1]) or "●" in m[1] or norm(m[1]) in GENERIC or m[1].count("(") != m[1].count(")"):
        return None
    if set(fold(m[2]).split()) & {"cover", "napisy", "tribute", "karaoke"} and fold(m[1]) != fold(tags.get("artist")):
        return None                                      # „Beautiful - Christina Aguilera (Jazz Cover)”: tu kolejność bywa dowolna
    a, t = m[1].strip(), strip_junk(m[2])
    old = fold(tags.get("artist"))
    if old and old == fold(t) and old != fold(a):
        a, t = t, strip_junk(a)
    return (a, t) if t else None


def good_tags(tags, name):
    """Tagi, których nie ma po co ruszać: jest tytuł i wykonawca, bez śmieci i numerów, a jedno i drugie zgadza się z nazwą pliku."""
    t, a = tags.get("title") or "", tags.get("artist") or ""
    if not t.strip() or not a.strip() or norm(a) in GENERIC or name_pair(t, {}) or strip_junk(t) != t.strip() or tidy_name(t) != t.strip():
        return False
    where = cut(fold(name)) or fold(name)

    def inside(text):
        words = fold(GROUP.sub(" ", text)).split() or fold(text).split()
        return bool(words) and sum((cut(w) or w) in where for w in words) * 3 >= len(words) * 2
    return inside(t) and inside(a)


def cover_by(tags, name):
    """Cover, przy którym tag podaje wykonawcę spoza nazwy pliku: „Losing My Religion - R.E.M. (Acoustic Cover)”,
    wykonawca River Crombie. W nazwie jest wtedy autor oryginału, więc ani tagów, ani okładki nie wolno brać od niego."""
    artist, text = tags.get("artist") or "", f"{name} {tags.get('title') or ''}"
    if not re.search(r"\b(cover(ed)?|tribute|karaoke)\b", text, re.I) or not artist.strip() or norm(artist) in GENERIC:
        return ""
    a = cut(fold(artist)) or fold(artist)
    return "" if a.replace(" ", "") in fold(name).replace(" ", "") else artist


def clean_tags(tags, name, channel="", song=None, off=None, order_ok=lambda _a, _t: True, safe=False):
    """Porządny tytuł i wykonawca albo {}, gdy nie wiadomo, kto wykonuje: wtedy tagi zostają, jak były."""
    old_t, old_a = " ".join((tags.get("title") or "").split()), " ".join((tags.get("artist") or "").split())
    if safe and good_tags(tags, name):
        return {"title": tags["title"], "artist": tags["artist"]}
    if cover_by(tags, name):
        return {}
    pair = name_pair(name, tags)
    if off and off.get("title"):
        def group(m):
            w = set(fold(m[1]).split())
            edition = not re.match(r"(feat|ft|with)\b", fold(m[1])) or "orchestra" in w
            strange = edition and not w & set(fold(f"{name} {old_t}").split())      # dopisek wydania, którego w pliku nie ma
            return " " if w and (w <= SAME_VERSION and w & VERSION or strange) else m[0]
        artist, title = off["artist"], " ".join(GROUP.sub(group, off["title"]).split()) or off["title"]
        title = re.sub(r"(?i)\s[-–—]\s[^-–—]*\bremaster(ed)?\b[^-–—]*$", "", title)
        if pair and split_artists(pair[0]) > split_artists(artist):
            artist = pair[0]                              # „MEDUZA, Goodboys” mówi więcej niż samo „MEDUZA”
        elif split_artists(old_a) > split_artists(artist) and fold(old_a) != fold(artist):
            artist = old_a
        back = swapped(name)
        if back and fold(split_version(title)[0]) == fold(split_version(back[1])[0]) and split_artists(back[0]) > split_artists(artist):
            artist = back[0]                              # „Postmodern Jukebox ft. Maris”
        feat = r"\b(feat|ft)\b"
        if re.search(feat, old_t, re.I) and not re.search(feat, title, re.I) and not name_pair(old_t, {}) and old_t == strip_junk(old_t) \
                and fold(split_version(title)[0]) in fold(old_t):
            title = old_t
        return {"title": title, "artist": artist}
    if song and not song.get("doubt") and song["artist"]:
        return {"title": song["title"], "artist": song["artist"]}
    where = cut(fold(name)) or fold(name)
    close = pair and similarity(old_t, pair[1]) >= 0.8 and (similarity(old_a, pair[0]) >= 0.8 or
                                                            f" {fold(old_a)} ".find(f" {fold(pair[0])} ") >= 0)
    good = (old_t and old_a and norm(old_a) not in GENERIC and tidy_name(old_t) == old_t == strip_junk(old_t)
            and not name_pair(old_t, {}) and (close or (cut(fold(old_a)) or fold(old_a)) in where))
    if good:
        return {"title": old_t, "artist": old_a}
    if pair:
        hint = cut(fold(pair[0]))                        # wykonawca jest też nazwą kanału albo był już w tagu: kolejność pewna
        sure = len(hint) >= 3 and (hint in cut(fold(channel)) or hint in cut(fold(old_a)))
        return {"title": pair[1], "artist": pair[0]} if sure or order_ok(*pair) else {}
    known = channel_artist(channel) if (channel or "").endswith(" - Topic") else ""
    if known:
        return {"title": strip_junk(tidy_name(name)), "artist": known}
    return {"title": strip_junk(tidy_name(old_t))} if old_t and tidy_name(old_t) != old_t else {}


def rename_file(path, title):
    name = file_name(title)
    folder, old = os.path.split(path)
    if not name or name + ".mp3" == old:
        return path
    dst, n = os.path.join(folder, name + ".mp3"), 2
    while os.path.exists(dst) and os.path.normcase(dst) != os.path.normcase(path):
        if os.path.normcase(os.path.join(folder, f"{name} ({n}).mp3")) == os.path.normcase(path):
            return path
        dst, n = os.path.join(folder, f"{name} ({n}).mp3"), n + 1
    os.rename(path, dst)
    return dst


def image_likeness(a, b):
    """Korelacja dwóch małych obrazków: 1 = ten sam, ok. 0 = zupełnie inny."""
    n = len(a)
    ma, mb = sum(a) / n, sum(b) / n
    va, vb = sum((x - ma) ** 2 for x in a), sum((y - mb) ** 2 for y in b)
    if not va or not vb:
        return 0.0
    return sum((x - ma) * (y - mb) for x, y in zip(a, b)) / (va * vb) ** 0.5


def rank_candidates(cands, stem, info):
    """Uzupełnia sim/sure i sortuje. sure=True tylko, gdy zgadza się tytuł ORAZ długość lub kanał."""
    dur = info.get("duration")
    artist = norm(info["tags"].get("artist"))
    for i, c in enumerate(cands):
        names = list(dict.fromkeys([stem, tidy_name(stem)] + ([info["tags"]["title"]] if info["tags"].get("title") else [])))
        c["sim"] = max(similarity(n, t) for n in names
                       for t in (c["title"], f"{c['channel']} {c['title']}", plain_title(c["title"])))
        diff = abs(dur - c["duration"]) if dur and c["duration"] else None
        same_channel = bool(artist) and artist == norm(c["channel"])
        # plik krótszy od filmu jest w porządku: SponsorBlock wycina fragmenty
        fits = bool(dur and c["duration"] and 0.5 * c["duration"] <= dur <= c["duration"] + 3)
        c["diff"], c["matches"] = diff, c["sim"] >= 0.86
        c["sure"] = ((c["sim"] >= 0.86 and diff is not None and diff <= 3)
                     or (c["sim"] >= 0.97 and same_channel and fits)
                     # długi, identyczny tytuł wystarcza, nawet gdy plik jest trochę krótszy (wycięte wstępy)
                     or (c["sim"] >= 0.97 and len(cut(stem)) >= 20 and fits and dur >= 0.75 * c["duration"]))
        c["other"] = min((other_version(n, c["title"]) for n in names), key=len)
        if c["other"]:                                # np. nazwa bez remiksu, a film to remix: niech zdecyduje człowiek
            c["sure"] = c["matches"] = False
        c["order"] = (not c["sure"], bool(c["other"]), not same_channel, -round(c["sim"], 1),
                      diff if diff is not None else 1e9, i)
    return sorted(cands, key=lambda c: c["order"])


# ------------------------------------------------------------------ silnik: ffmpeg, yt-dlp, sieć

OWN_MARK = "Album cover (own)"                 # wstawiona ręcznie z pliku albo z linku: Start nigdy jej nie zamienia
OFFICIAL_MARK = "Album cover (official)"       # opis obrazka w pliku: po nim poznajemy, że okładka jest już oficjalna


class Engine:
    deezer_lock, deezer_next, deezer_off = threading.Lock(), 0.0, 0.0
    album_cache = {}

    covers = None                                       # wspólne dla wszystkich, ustawia je okno programu

    def __init__(self, settings, history=None):
        self.settings, self.history = settings, history
        self.stop = threading.Event()
        self.procs = set()
        self.lock = threading.Lock()
        self.search_slots = threading.Semaphore(2)
        self.acoustid_slot = threading.Lock()

    # --- narzędzia
    def _dirs(self):
        exe = find_own_exe()
        dirs = [os.path.dirname(exe or os.path.abspath(__file__)),
                r"C:\ytdlp", r"C:\ytdlp\bin", r"C:\ytdlp\ffmpeg", r"C:\ytdlp\ffmpeg\bin",
                r"C:\yt-dlp", r"C:\ffmpeg\bin", r"C:\ffmpeg", r"C:\Program Files\ffmpeg\bin"]
        for key in ("ytdlp", "ffmpeg"):
            if self.settings.get(key):
                dirs.insert(0, os.path.dirname(self.settings[key]))
        return dirs

    def tool(self, key):
        chosen = self.settings.get(key)
        if chosen and os.path.isfile(chosen):
            return chosen
        name = {"ytdlp": "yt-dlp"}.get(key, key)
        for d in self._dirs():                       # stałe miejsca przed PATH – w PATH bywa stara kopia
            p = os.path.join(d, name + (".exe" if WIN else ""))
            if os.path.isfile(p):
                return p
        return shutil.which(name)

    def need(self, key):
        p = self.tool(key)
        if not p:
            raise AppError(tr("Nie znalazłem {} – wskaż w Ustawieniach", 'yt-dlp.exe' if key == 'ytdlp' else 'ffmpeg.exe'))
        return p

    def run(self, cmd, timeout=180, binary=False):
        if self.stop.is_set():
            raise Stopped
        try:
            p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, creationflags=NO_WINDOW)
        except OSError as e:
            raise AppError(tr("Nie da się uruchomić {}: {}", os.path.basename(cmd[0]), e.strerror or e))
        with self.lock:
            self.procs.add(p)
        if self.stop.is_set():
            self._kill(p)
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            self._kill(p)
            p.communicate()
            raise AppError(tr("{} nie odpowiedział przez {} s", os.path.basename(cmd[0]), timeout))
        finally:
            with self.lock:
                self.procs.discard(p)
        if self.stop.is_set():
            raise Stopped
        return p.returncode, out if binary else out.decode("utf-8", "replace"), err.decode("utf-8", "replace")

    @staticmethod
    def _kill(p):
        try:
            if WIN:      # yt-dlp.exe odpala proces potomny
                subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], creationflags=NO_WINDOW,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            else:
                p.kill()
        except OSError:
            pass

    def stop_all(self):
        self.stop.set()
        with self.lock:
            procs = list(self.procs)
        for p in procs:
            self._kill(p)

    # --- MP3
    def read_mp3(self, path):
        _rc, out, err = self.run([self.need("ffmpeg"), "-hide_banner", "-i", "file:" + path,
                                  "-map_metadata", "0", "-f", "ffmetadata", "-"])
        if not re.search(r"Stream #0:\d+.*Audio:", err):
            raise AppError(tr("To nie wygląda na poprawny plik muzyczny"))
        tags, key = {}, None
        for line in re.split(r"(?<!\\)\n", out.replace("\r\n", "\n")):
            if line.startswith((";", "[")) or "=" not in line:
                continue
            m = re.match(r"((?:\\.|[^=\\])+)=(.*)", line, re.S)
            if m:
                key, val = (re.sub(r"\\(.)", r"\1", g, flags=re.S) for g in m.groups())
                tags.setdefault(key.lower(), val)
        m = re.search(r"Duration: (\d+):(\d+):([\d.]+)", err)
        dur = int(m[1]) * 3600 + int(m[2]) * 60 + float(m[3]) if m else None
        m = re.search(r"Stream #0:\d+.*Audio:.*?(\d+) kb/s", err)
        return {"tags": tags, "duration": dur, "cover": "(attached pic)" in err, "kbps": int(m[1]) if m else 0,
                "official": OFFICIAL_MARK in err or OWN_MARK in err, "own": OWN_MARK in err, "wide": self._is_wide(err)}

    @staticmethod
    def _is_wide(err):
        m = re.search(r"Video:.*? (\d{2,5})x(\d{2,5})", err)
        return not m or int(m[1]) / int(m[2]) > 1.5

    def tiny(self, src, wide):
        """Obrazek zmniejszony do 32 px w odcieniach szarości, do porównywania okładek."""
        rc, out, _e = self.run([self.need("ffmpeg"), "-v", "error", "-i", "file:" + src, "-map", "0:v:0",
                                "-frames:v", "1", "-vf", f"scale=32:{18 if wide else 24}:flags=area,format=gray",
                                "-f", "rawvideo", "-"], binary=True)
        return out if rc == 0 and len(out) == 32 * (18 if wide else 24) else None

    def match_by_cover(self, path, info, cands):
        """Film, którego miniaturka jest już okładką w pliku (np. wbudowaną bez zapisanego linku)."""
        mine = self.tiny(path, info["wide"])
        if not mine or max(mine) - min(mine) < 24:   # jednolity obrazek nic nie mówi
            return None
        best = []
        with tempfile.TemporaryDirectory(prefix="coverme_") as tmp:
            for c in cands[:8]:
                if c["sim"] < 0.5 and not (c["diff"] is not None and c["diff"] <= 10):
                    continue
                img = os.path.join(tmp, c["id"] + ".jpg")
                try:
                    with open(img, "wb") as f:
                        f.write(self.http(f"https://i.ytimg.com/vi/{c['id']}/{'mq' if info['wide'] else 'hq'}default.jpg"))
                except OSError:
                    continue
                other = self.tiny(img, info["wide"])
                if other:
                    best.append((image_likeness(mine, other), c))
        best.sort(key=lambda x: -x[0])
        return best[0][1] if best and best[0][0] >= 0.97 else None

    def audio_md5(self, path):
        rc, out, _ = self.run([self.need("ffmpeg"), "-v", "error", "-i", "file:" + path,
                               "-map", "0:a:0", "-c", "copy", "-f", "md5", "-"])
        return out.strip() if rc == 0 else None

    def same_audio(self, a, b):
        """Porównuje ramka po ramce. Stare pliki miewają na końcu śmieci (resztki tagów APE), które ffmpeg bierze
        za dźwięk i ucina, dlatego różnica w kilku ostatnich ramkach nie przeszkadza."""
        def frames(path):
            rc, out, _e = self.run([self.need("ffmpeg"), "-v", "error", "-i", "file:" + path,
                                    "-map", "0:a:0", "-c", "copy", "-f", "framemd5", "-"])
            return [ln.split(",")[5].strip() for ln in out.splitlines() if ln.count(",") >= 5 and ln[0] != "#"] if rc == 0 else []
        x, y = frames(a), frames(b)
        same = next((i for i, (p, q) in enumerate(zip(x, y)) if p != q), min(len(x), len(y)))
        return same > 20 and max(len(x), len(y)) - same <= 5

    def keep_cover(self, path):
        """Kopia obecnej okładki na wypadek cofania. Niepowodzenie niczego nie zatrzymuje."""
        if not self.covers or self.covers.get(path):
            return None
        base = os.path.join(self.covers.dir, "nowa-" + uuid.uuid4().hex)
        rc, _o, _e = self.run([self.need("ffmpeg"), "-y", "-v", "error", "-i", "file:" + path, "-map", "0:v:0", "-c", "copy",
                               "-frames:v", "1", "-f", "image2pipe", "file:" + base + ".src"])
        try:
            if rc != 0:
                return None
            with open(base + ".src", "rb") as f:
                jpg = f.read(2) == b"\xff\xd8"
            if jpg:
                os.replace(base + ".src", base + ".tmp")
            else:                                        # PNG z YouTube zajmuje ponad 1 MB, JPG kilka razy mniej
                rc, _o, _e = self.run([self.need("ffmpeg"), "-y", "-v", "error", "-i", "file:" + base + ".src", "-frames:v", "1",
                                       "-vf", "format=yuvj444p", "-q:v", "2", "-f", "mjpeg", "file:" + base + ".tmp"])
            return base + ".tmp" if rc == 0 and os.path.getsize(base + ".tmp") else None
        except OSError:
            return None
        finally:
            try:
                os.remove(base + ".src")
            except OSError:
                pass

    def embed(self, path, png, tags, step, official=False):
        """Te same opcje ffmpeg, których używa yt-dlp (EmbedThumbnailPP) dla mp3.
        png=None: tylko tagi, okładka zostaje taka, jaka jest."""
        meta = [x for k, v in tags.items() for x in ("-metadata", f"{k}={v}")]
        cover = (["-map", "0:a:0", "-map", "1:0"], ["-metadata:s:v", "title=" + (OWN_MARK if official == "own" else OFFICIAL_MARK if official else "Album cover"),
                                                    "-metadata:s:v", "comment=Cover (front)"])
        flac = is_flac(path)
        kind = ["-disposition:v", "attached_pic", "-f", "flac"] if flac else ["-f", "mp3"]
        part = os.path.join(os.path.dirname(path), f".coverme-{uuid.uuid4().hex[:8]}.part")
        try:
            step(75, tr("Wbudowuję okładkę") if png else tr("Zapisuję tagi"))
            rc, _o, err = self.run([
                self.need("ffmpeg"), "-y", "-hide_banner", "-loglevel", "error",
                "-i", "file:" + path, *(["-i", "file:" + png] if png else []),
                "-c", "copy", *(cover[0] if png else ["-map", "0"]), *([] if flac else ["-write_id3v1", "1", "-id3v2_version", "3"]),
                *(cover[1] if png or official == "own" else []), *meta, *kind, "file:" + part], timeout=600)
            if rc != 0 or not os.path.isfile(part):
                raise AppError("ffmpeg: " + (err.strip().splitlines() or [tr("nieznany błąd")])[-1])
            step(90, tr("Sprawdzam plik"))
            new, old_md5 = self.read_mp3(part), self.audio_md5(path)
            if not new["cover"] and (png or self.read_mp3(path)["cover"]):
                raise AppError(tr("Okładka się nie zapisała – oryginał bez zmian"))
            if (not old_md5 or old_md5 != self.audio_md5(part)) and not self.same_audio(path, part):
                raise AppError(tr("Dźwięk po zapisie się nie zgadza – oryginał bez zmian"))
            before = self.keep_cover(path) if png else None
            st = os.stat(path)
            os.utime(part, (st.st_atime, st.st_mtime))     # data pliku zostaje stara
            for attempt in range(6):
                try:
                    os.replace(part, path)
                    if before:
                        self.covers.add(path, before)
                    break
                except PermissionError:
                    if attempt == 5:
                        raise AppError(tr("Plik jest zajęty lub tylko do odczytu (może gra w odtwarzaczu?)"))
                    time.sleep(0.5)
        except OSError as e:
            raise AppError(tr("Nie da się zapisać: {}", e.strerror or e))
        finally:
            try:
                os.remove(part)
            except OSError:
                pass

    def own_image(self, src, tmp):
        """Obrazek z dysku albo z linku, przerobiony na JPG najwyżej 1200 px. Link do strony też działa, jeśli strona podaje swój obrazek."""
        src = src.strip().strip('"')
        raw = os.path.join(tmp, "own.src")
        if re.match(r"data:image/", src):
            try:
                data = base64.b64decode(src.split(",", 1)[1])
            except (ValueError, IndexError):
                raise AppError(tr("Ten link do obrazka jest ucięty"))
        elif re.match(r"https?://", src, re.I):
            data = self.web_image(src, tmp)
        else:
            try:
                with open(src, "rb") as f:
                    data = f.read(60_000_000)
            except OSError:
                raise AppError(tr("Nie ma takiego pliku. Wklej link zaczynający się od http albo wybierz obrazek z dysku"))
        with open(raw, "wb") as f:
            f.write(data)
        dst = os.path.join(tmp, f"own-{uuid.uuid4().hex[:6]}.jpg")
        rc, _o, _e = self.run([self.need("ffmpeg"), "-y", "-hide_banner", "-loglevel", "error", "-i", "file:" + raw, "-map", "0:v:0", "-frames:v", "1",
                               "-vf", "scale='min(1200,iw)':'min(1200,ih)':force_original_aspect_ratio=decrease,format=yuvj420p",
                               "-q:v", "2", "-update", "1", "file:" + dst])
        if rc != 0 or not os.path.isfile(dst):
            raise AppError(tr("To nie jest obrazek, który da się odczytać"))
        return dst

    def web_image(self, url, tmp):
        q = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        if "/imgres" in url and q.get("imgurl"):          # link z wyników Grafiki Google
            url = q["imgurl"][0]
        if youtube_id(url):
            with open(self.fetch_cover(url, tmp, lambda _p, _t: None), "rb") as f:
                return f.read()
        for page in (True, False):
            if not re.match(r"https?://", url, re.I):
                break
            try:
                data = self.http(url)
            except urllib.error.HTTPError as e:
                raise AppError(tr("Strona nie chce dać tego obrazka (błąd {}). Zapisz go na dysk i wybierz z pliku", e.code))
            except (OSError, ValueError):
                raise AppError(tr("Nie da się pobrać z tego linku"))
            if not re.match(rb"\s*(<!doctype|<html|<head|<\?xml|<!--)", data[:300], re.I):
                return data
            if page:                                       # to strona, nie obrazek: bierze ten, którym się przedstawia
                text = data.decode("utf-8", "replace")
                m = re.search(r"""<meta[^>]+(?:property|name)=["'](?:og|twitter):image(?::url)?["'][^>]*>""", text, re.I)
                m = m and re.search(r"""content=["']([^"']+)""", m[0], re.I)
                if not m:
                    break
                url = urllib.parse.urljoin(url, html.unescape(m[1]))
        raise AppError(tr("To link do strony, a nie do obrazka. Kliknij obrazek prawym → „Kopiuj adres obrazu”"))

    def set_own(self, path, img):
        self.embed(path, img, {}, lambda _p, _t: None, "own")
        return path

    def original_cover(self, path):
        """Okładka, z którą plik był na początku. Nieruszany plik ma ją w sobie, więc wystarczy ją oznaczyć jako do zostawienia."""
        kept = self.covers.get(path) if self.covers else None
        if kept:
            return self.set_own(path, kept)
        info = self.read_mp3(path)
        if info["own"]:
            return path
        if info["cover"] and not info["official"]:
            return self.set_own(path, None)
        if not info["cover"]:
            raise AppError(tr("Ten plik nie ma okładki i nie mam jej kopii"))
        link = self._from_tags(info["tags"])             # podmieniona, zanim program zaczął robić kopie
        if not youtube_id(link):
            raise AppError(tr("Nie mam kopii oryginalnej okładki, a w pliku nie ma linku do filmu"))
        with tempfile.TemporaryDirectory(prefix="coverme_") as tmp:
            return self.set_own(path, self.fetch_cover(link, tmp, lambda _p, _t: None))

    def drop_cover(self, path):
        """Usuwa okładkę z pliku, dźwięk i tagi zostają."""
        part = os.path.join(os.path.dirname(path), f".coverme-{uuid.uuid4().hex[:8]}.part")
        flac = is_flac(path)
        try:
            rc, _o, err = self.run([self.need("ffmpeg"), "-y", "-hide_banner", "-loglevel", "error", "-i", "file:" + path,
                                    "-map", "0:a:0", "-c", "copy", *([] if flac else ["-write_id3v1", "1", "-id3v2_version", "3"]),
                                    "-f", "flac" if flac else "mp3", "file:" + part], timeout=600)
            if rc != 0 or not os.path.isfile(part):
                raise AppError("ffmpeg: " + (err.strip().splitlines() or [tr("nieznany błąd")])[-1])
            new, old_md5 = self.read_mp3(part), self.audio_md5(path)
            if new["cover"]:
                raise AppError(tr("Okładki nie udało się usunąć – oryginał bez zmian"))
            if (not old_md5 or old_md5 != self.audio_md5(part)) and not self.same_audio(path, part):
                raise AppError(tr("Dźwięk po zapisie się nie zgadza – oryginał bez zmian"))
            before = self.keep_cover(path)
            st = os.stat(path)
            os.utime(part, (st.st_atime, st.st_mtime))
            for attempt in range(6):
                try:
                    os.replace(part, path)
                    if before:
                        self.covers.add(path, before)
                    return
                except PermissionError:
                    if attempt == 5:
                        raise AppError(tr("Plik jest zajęty lub tylko do odczytu (może gra w odtwarzaczu?)"))
                    time.sleep(0.5)
        except OSError as e:
            raise AppError(tr("Nie da się zapisać: {}", e.strerror or e))
        finally:
            try:
                os.remove(part)
            except OSError:
                pass

    # --- sieć
    def http(self, url, limit=20_000_000):
        if self.stop.is_set():
            raise Stopped
        with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=20) as r:
            return r.read(limit)

    def to_png(self, src, dst, extra=()):
        rc, _o, err = self.run([self.need("ffmpeg"), "-y", "-hide_banner", "-loglevel", "error",
                                "-f", "image2", "-pattern_type", "none", "-i", "file:" + src,
                                *extra, "-update", "1", "file:" + dst])
        if rc != 0 or not os.path.isfile(dst):
            raise AppError(tr("Nie da się przerobić miniaturki: ") + (err.strip().splitlines() or ["?"])[-1])

    def ytdlp(self, url, good, *args):
        """(wyjście, błędy) yt-dlp. Najpierw bez ciasteczek; z ciasteczkami Firefoksa tylko YouTube i tylko, gdy włączone w ustawieniach."""
        tries = [()] + ([("--cookies-from-browser", "firefox")] if self.settings.get("cookies") and youtube_id(url) else [])
        out = err = ""
        for cookies in tries:
            _rc, out, err = self.run([self.need("ytdlp"), "--ignore-config", *cookies, "--no-playlist", "--skip-download",
                                      "--ignore-no-formats-error", *args, "--", url])
            if good(out):
                break
        return out, err

    def fetch_cover(self, url, tmp, step):
        """Zwraca ścieżkę do PNG/JPG z najlepszą miniaturką."""
        vid = youtube_id(url)
        net_err = None
        if vid:
            step(50, tr("Pobieram okładkę"))
            for name in THUMB_NAMES[:4]:
                for folder, ext in (("vi_webp", "webp"), ("vi", "jpg")):
                    try:
                        data = self.http(f"https://i.ytimg.com/{folder}/{vid}/{name}.{ext}")
                    except urllib.error.HTTPError:
                        continue                    # nie ma tego rozmiaru
                    except OSError as e:
                        net_err = e
                        break
                    src = os.path.join(tmp, "cover." + ext)
                    with open(src, "wb") as f:
                        f.write(data)
                    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
                        step(65, tr("Zamieniam na PNG"))
                        if ext != "webp":
                            os.replace(src, src := os.path.join(tmp, "cover.webp"))
                        dst = os.path.join(tmp, "cover.png")
                        self.to_png(src, dst)
                        return dst
                    if data[:2] == b"\xff\xd8":
                        return src
                if net_err:
                    break
        if not music_site(url):
            raise AppError(tr("Link w pliku nie prowadzi do YouTube ani innego znanego serwisu z muzyką"))
        step(55, tr("Pobieram przez yt-dlp"))
        png = os.path.join(tmp, "ytdlp.png")
        _o, err = self.ytdlp(url, lambda _out: os.path.isfile(png), "--write-thumbnail", "--convert-thumbnails", "png",
                             "--ffmpeg-location", self.need("ffmpeg"), "-o", os.path.join(tmp, "ytdlp.%(ext)s"))
        if os.path.isfile(png):
            return png
        msg = [ln for ln in err.splitlines() if "ERROR" in ln]
        if net_err and not msg:
            raise AppError(tr("Brak połączenia z YouTube: {}", net_err))
        raise AppError(msg[-1] if msg else tr("Nie ma miniaturki dla tego filmu"))

    # --- oficjalne okładki: publiczna wyszukiwarka Deezera, bez klucza (limit 50 zapytań na 5 s)
    def deezer(self, what, **params):
        url = f"https://api.deezer.com/{what}" + ("?" + urllib.parse.urlencode(params) if params else "")
        for attempt in range(3):
            if time.monotonic() < Engine.deezer_off:         # przed chwilą nie odpowiadał: nie czekaj przy każdym pliku
                raise AppError(tr("Deezer nie odpowiada"))
            with Engine.deezer_lock:
                wait = Engine.deezer_next - time.monotonic()
                if wait > 0:
                    self.stop.wait(wait)
                Engine.deezer_next = time.monotonic() + 0.15
            try:
                d = json.loads(self.http(url))
            except (OSError, ValueError):
                if attempt == 2:
                    Engine.deezer_off = time.monotonic() + 60
                    raise AppError(tr("Deezer nie odpowiada"))
                self.stop.wait(1)
                continue
            if isinstance(d, dict) and d.get("error"):
                if d["error"].get("code") == 4 and attempt < 2:      # za dużo zapytań
                    self.stop.wait(5)
                    continue
                raise AppError("Deezer: " + str(d["error"].get("message") or "błąd"))
            return d if isinstance(d, dict) else {}
        raise AppError(tr("Deezer: za dużo zapytań"))

    def is_compilation(self, album_id):
        if album_id not in Engine.album_cache:
            d = self.deezer(f"album/{int(album_id)}")
            Engine.album_cache[album_id] = (d.get("record_type") == "compile"
                                            or fold((d.get("artist") or {}).get("name")) in ("various artists", "various"))
        return Engine.album_cache[album_id]

    def official_cover(self, guesses, dur, text=""):
        """{'cover', 'artist', 'title', 'album'} albo None, gdy nie ma pewności."""
        def quoted(x):
            return re.sub(r'["\\]', " ", x).strip()
        for artist, base, ver in guesses:
            extra = " " + " ".join(sorted(ver)) if ver else ""
            for q in (f'artist:"{quoted(artist)}" track:"{quoted(base)}"', f"{quoted(artist)} {quoted(base)}{extra}"):
                found = rank_official(self.deezer("search", q=q[:250], limit=25).get("data") or [], artist, base, ver, dur, text)
                for f in found[:4]:
                    if f["album_id"] and self.is_compilation(f["album_id"]):
                        continue                         # okładka składanki to nie okładka utworu
                    return f
        return None

    def fans(self, name):
        """Ilu fanów ma w Deezerze wykonawca o dokładnie takiej nazwie; -1 = nie ma takiego."""
        key = ("fans", fold(name))
        if key not in Engine.album_cache:
            rows = self.deezer("search/artist", q=name[:100], limit=15).get("data") or []
            Engine.album_cache[key] = max([int(r.get("nb_fan") or 0) for r in rows if fold(r.get("name")) == key[1]], default=-1)
        return Engine.album_cache[key]

    def order_ok(self, artist, title, offline=True):
        """Czy to na pewno „Wykonawca - Tytuł”, a nie „Blurred Lines - Postmodern Jukebox”."""
        right = re.split(r"\s[-–—]\s|\s*[:|]\s|\s(?:feat|ft)\b", GROUP.sub(" ", title), flags=re.I)[0].strip()
        if not right:
            return True
        try:
            b = self.fans(right)
            return b < 0 or max(self.fans(a) for a in split_artists(artist) or {artist}) * 3 >= b
        except AppError:
            return offline                               # Deezer nie odpowiada: zwykła kolejność jest dużo częstsza

    def put_back(self, path, tags, link, dur, step):
        """Naprawia tagi wpisane na odwrót (wykonawca „Blurred Lines”, tytuł „Postmodern Jukebox”). Zwraca nowe tagi albo {}."""
        name, a, t = base_name(path), tags.get("artist") or "", tags.get("title") or ""
        m = re.match(r"(.+?)\s+[-–—]\s+(.+)", tidy_name(name))
        if not m or fold(a) != fold(m[1]) or fold(t) not in (fold(m[2]), fold(strip_junk(m[2]))):
            return {}
        step(30, tr("Sprawdzam, kto wykonuje"))
        right = re.split(r"\s[-–—]\s|\s*[:：|]\s|\s(?:feat|ft)\b", GROUP.sub(" ", m[2]), flags=re.I)[0].strip()
        try:
            known = max((self.fans(x) for x in split_artists(right)), default=-1)
            if known < 1000 or max(self.fans(x) for x in split_artists(a)) * 3 >= known:
                return {}
            back = swapped(name)
            if back:
                base, ver = split_version(back[1])
                if self.official_cover([(re.split(r"\s(?:feat|ft)\b", back[0], flags=re.I)[0], base, ver)], dur):
                    return {"artist": back[0], "title": back[1]}
                return {}                                # bez potwierdzenia nie rusza: „Frankee - Black Heart” jest dobrze
            if max(self.fans(x) for x in split_artists(a)) >= 0:
                return {}
            film = self.video_info(link) if youtube_id(link) else {}
        except (AppError, OSError, ValueError):
            return {}
        # cover, w nazwie są dwaj wykonawcy: wracają tagi z filmu, czyli jego pełny tytuł i kanał
        if film.get("title") and film.get("channel") and fold(a) not in fold(film["channel"]):
            return {"artist": channel_artist(film["channel"]) or film["channel"], "title": film["title"]}
        return {}

    def album_cover(self, tags):
        """FLAC-i to zwykle całe płyty, więc szukamy po wykonawcy i albumie."""
        artist, album = tags.get("album_artist") or tags.get("artist") or "", tags.get("album") or ""
        base = GROUP.sub(" ", album).strip() or album
        if not artist or not base:
            return None
        key = ("album", fold(artist), fold(album))
        if key not in Engine.album_cache:
            found = None
            for q in (f'artist:"{artist}" album:"{base}"', f"{artist} {base}"):
                rows = [a for a in self.deezer("search/album", q=q.replace("\\", " ")[:250], limit=25).get("data") or []
                        if split_artists((a.get("artist") or {}).get("name")) & split_artists(artist)
                        and fold(GROUP.sub(" ", a.get("title") or "")) == fold(base)
                        and (a.get("cover_xl") or "").startswith("https://") and "/cover//" not in a["cover_xl"]]
                if rows:
                    a = next((x for x in rows if fold(x["title"]) == fold(album)), rows[0])
                    found = {"cover": a["cover_xl"], "artist": a["artist"]["name"], "title": "", "album": a["title"]}
                    break
            Engine.album_cache[key] = found
        return Engine.album_cache[key]

    def fetch_official(self, off, tmp, step):
        step(60, tr("Pobieram oficjalną okładkę"))
        try:
            data = self.http(off["cover"])
        except OSError:
            return None
        if data[:2] != b"\xff\xd8" or len(data) < 5000:
            return None
        dst = os.path.join(tmp, "official.jpg")
        with open(dst, "wb") as f:
            f.write(data)
        return dst

    def try_official(self, step, tmp, path, info, meta, notes):
        """Plik z oficjalną okładką albo None. Brak odpowiedzi Deezera nie psuje reszty, idzie wtedy YouTube."""
        step(52, tr("Szukam oficjalnej okładki"))
        tags, meta = info["tags"], meta or {}
        try:
            off = self.album_cover(tags) if is_flac(path) else None
            if not off:
                off = self.official_cover(song_guesses(meta.get("song"), meta.get("title"), meta.get("channel"), tags,
                                                       base_name(path)), info["duration"],
                                          " ".join((base_name(path), tags.get("title") or "", meta.get("title") or "")))
            who = cover_by(tags, base_name(path))
            if off and who and fold(who).replace(" ", "") not in fold(off["artist"]).replace(" ", ""):
                notes.append(tr("cover, więc bez okładki oryginału ({})", off['artist']))
                off = None
            img = self.fetch_official(off, tmp, step) if off else None
        except AppError as e:
            notes.append(str(e))
            return None
        if img:
            notes.append(tr("oficjalna okładka: {} – {}", off['artist'], off['album']))
            info["off"] = off if off["title"] else None
        return img

    def id_from_name(self, stem):
        """ID z nazwy pliku, potwierdzone w YouTube (11 liter w nawiasie to nie zawsze ID)."""
        m = re.search(rf"\[({ID_RE})\]\s*$", stem)
        strong = bool(m)
        m = m or re.search(rf"-({ID_RE})$", stem)
        if not m:
            return None
        vid = m.group(1)
        meta = {"url": "https://www.youtube.com/watch?v=" + vid}
        try:
            meta.update(self.video_info(meta["url"]))
        except urllib.error.HTTPError as e:
            return meta if strong and e.code in (401, 403) else None    # prywatny / bez osadzania
        except (OSError, ValueError):
            return meta if strong else None
        return meta if strong or similarity(stem[:m.start()], meta["title"]) >= 0.5 else None

    def find_artist(self, path, title, url, dur):
        """Wykonawca do gołego tytułu: z oficjalnego kanału „X - Topic” albo z AcoustID. Zwykły kanał to za mało,
        bo wrzucający to często nie wykonawca."""
        if youtube_id(url):
            try:
                channel = self.video_info(url)["channel"]
                if channel.endswith("Topic") or norm(channel) in GENERIC:
                    artist = channel_artist(channel) or self.release_artist(url)
                    if artist:
                        return artist
            except (OSError, ValueError, AppError):
                pass
        if self.settings.get("acoustid") and dur and dur <= SHAZAM_MAX:
            try:
                song = self.acoustid(path, dur, lambda _p, _t: None)
                if song and song["artist"] and similarity(song["title"], title) >= 0.86:
                    return song["artist"]
            except AppError:
                pass
        return ""

    def release_artist(self, url):
        """Wykonawca z opisu utworu na zbiorczym kanale (yt-dlp czyta tam „Tytuł · Wykonawca”)."""
        def parse(out):
            try:
                return json.loads(out.strip().splitlines()[-1])
            except (ValueError, IndexError):
                return None
        names = parse(self.ytdlp(url, parse, "--no-warnings", "--print", "%(artists)j")[0])
        names = [n for n in names if isinstance(n, str) and norm(n) not in GENERIC] if isinstance(names, list) else []
        return ", ".join(names[:3])

    def video_info(self, url):
        q = urllib.parse.urlencode({"url": url, "format": "json"})
        d = json.loads(self.http("https://www.youtube.com/oembed?" + q))
        return {"title": d.get("title") or "", "channel": d.get("author_name") or ""}

    # --- Shazam (nieoficjalnie, tak jak robi to biblioteka shazamio); wysyłany jest odcisk, nie dźwięk
    def shazam(self, path, dur, step):
        """{'title', 'artist'} albo None. Próbuje w dwóch miejscach nagrania."""
        self.check_pause()
        try:
            from shazamio_core import Recognizer
        except ImportError:
            raise AppError(tr("Brak biblioteki do Shazama: pip install shazamio-core"))

        async def signature(data):
            return await Recognizer().recognize_bytes(data)
        spots = [dur * x for x in (0.35, 0.65)] if dur and dur > 40 else [0]
        for n, pos in enumerate(spots, 1):
            step(35 + 4 * n, tr("Rozpoznaję przez Shazam ({}/{})", n, len(spots)))
            with tempfile.TemporaryDirectory(prefix="coverme_") as tmp:
                wav = os.path.join(tmp, "s.wav")
                rc, _o, _e = self.run([self.need("ffmpeg"), "-y", "-v", "error", "-ss", f"{pos:.2f}", "-t", "12",
                                       "-i", "file:" + path, "-map", "0:a:0", "-ac", "1", "-ar", "16000", wav])
                if rc != 0 or not os.path.isfile(wav):
                    raise AppError(tr("Shazam: nie da się odczytać fragmentu nagrania"))
                with open(wav, "rb") as f:
                    data = f.read()
            try:
                sig = asyncio.run(signature(data))
            except Exception:
                continue                             # np. sama cisza w tym miejscu
            d = self.ask_shazam(sig, lambda t, p=35 + 4 * n: step(p, t))
            track, match = d.get("track") or {}, (d.get("matches") or [{}])[0]
            skew = max(abs(match.get("timeskew") or 0), abs(match.get("frequencyskew") or 0))
            if track.get("title") and skew <= 1e-3:  # większe odchylenie to zwykle pomyłka
                return {"title": track["title"], "artist": track.get("subtitle") or ""}
        return None

    @staticmethod
    def check_pause():
        left = ShazamPace.blocked()
        if left:
            raise LimitError(tr("Shazam: limit zapytań, przerwa jeszcze {}", fmt_time(left)))

    def wait_for_shazam(self, tell):
        while True:
            if self.stop.is_set():
                raise Stopped
            left = ShazamPace.next_at - time.monotonic()
            # tell przerywa czekanie, gdy ktoś w międzyczasie sam wybrał okładkę
            tell(tr("Shazam każe zwolnić, czekam {} s", int(left) + 1) if left > 4 else None)
            if left <= 0:
                return
            self.stop.wait(min(left, 1))

    def ask_shazam(self, sig, tell):
        body = {"timezone": sig.timezone, "timestamp": sig.timestamp, "context": {}, "geolocation": {},
                "signature": {"uri": sig.signature.uri, "samplems": sig.signature.samples}}
        url = (f"https://amp.shazam.com/discovery/v5/en-US/GB/iphone/-/tag/{str(uuid.uuid4()).upper()}/"
               f"{str(uuid.uuid4()).upper()}?sync=true&webv3=true&sampling=true&connected=&shazamapiversion=v3"
               "&sharehub=true&hubv5minorversion=v5.1&hidelb=true&video=v3")
        headers = {"X-Shazam-Platform": "IPHONE", "X-Shazam-AppVersion": "14.1.0", "Accept": "*/*",
                   "Accept-Language": "en-US", "Content-Type": "application/json",
                   "User-Agent": "Dalvik/2.1.0 (Linux; U; Android 5.0.2; VS980 4G Build/LRX22G)"}
        data = json.dumps(body).encode()
        with ShazamPace.lock:                        # zawsze po jednym
            for pause in (15, 30, 60, None):
                self.check_pause()
                self.wait_for_shazam(tell)
                try:
                    with urllib.request.urlopen(urllib.request.Request(url, data, headers), timeout=20) as r:
                        d = json.loads(r.read(5_000_000) or b"{}")
                    ShazamPace.ok()
                    return d if isinstance(d, dict) else {}
                except urllib.error.HTTPError as e:
                    if e.code != 429:
                        ShazamPace.ok()
                        raise AppError(tr("Shazam: błąd {}", e.code))
                    after = e.headers.get("Retry-After", "") if e.headers else ""
                    if pause is None or (after.isdigit() and int(after) > 120):
                        ShazamPace.slow_down(0)
                        ShazamPace.blocked_until = time.monotonic() + max(
                            ShazamPace.PAUSE, min(int(after), 3600) if after.isdigit() else 0)
                        self.check_pause()
                    ShazamPace.slow_down(max(pause, int(after) if after.isdigit() else 0))
                except (OSError, ValueError) as e:
                    ShazamPace.ok()
                    raise AppError(tr("Shazam: brak odpowiedzi ({})", e))

    def search(self, text):
        with self.search_slots:
            rc, out, err = self.run([self.need("ytdlp"), "--ignore-config", "--flat-playlist", "-J",
                                     "--no-warnings", "--", "ytsearch8:" + text])
        try:
            entries = json.loads(out).get("entries") or []
        except (ValueError, AttributeError):
            msg = [ln for ln in err.splitlines() if ln.strip()]
            raise AppError("yt-dlp: " + (msg[-1] if msg else tr("kod {}", rc)))
        return [{"id": e["id"], "title": e.get("title") or "", "duration": e.get("duration"),
                 "channel": e.get("channel") or e.get("uploader") or ""}
                for e in entries if e and re.fullmatch(ID_RE, e.get("id") or "")]

    # --- AcoustID (oficjalne API, potrzebny własny klucz aplikacji)
    def fingerprint(self, path):
        rc, out, _e = self.run([self.need("ffmpeg"), "-v", "error", "-t", "120", "-i", "file:" + path,
                                "-map", "0:a:0", "-f", "chromaprint", "-fp_format", "base64", "-"])
        if rc == 0 and out.strip():
            return out.strip().rstrip("=")           # fpcalc też nie daje dopełnienia base64
        tool = self.tool("fpcalc")                   # ffmpeg w wersji bez chromaprint
        if not tool:
            raise AppError(tr("AcoustID: ten ffmpeg nie ma chromaprint – wrzuć fpcalc.exe obok niego"))
        rc, out, _e = self.run([tool, "-json", "-length", "120", path])
        try:
            return json.loads(out)["fingerprint"]
        except (ValueError, KeyError, TypeError):
            raise AppError(tr("AcoustID: nie da się policzyć odcisku nagrania"))

    def raw_print(self, path):
        """Surowy odcisk pierwszych 2 minut, do porównania dwóch plików. None, gdy się nie da."""
        rc, out, _e = self.run([self.need("ffmpeg"), "-v", "error", "-t", "120", "-i", "file:" + path,
                                "-map", "0:a:0", "-f", "chromaprint", "-fp_format", "raw", "-"], binary=True)
        if rc == 0 and len(out) >= 80 * 4:
            return out
        tool = self.tool("fpcalc")
        if not tool:
            return None
        rc, out, _e = self.run([tool, "-raw", "-json", "-length", "120", path])
        try:
            fp = b"".join((int(x) & 0xFFFFFFFF).to_bytes(4, "little") for x in json.loads(out)["fingerprint"])
        except (ValueError, KeyError, TypeError):
            return None
        return fp if len(fp) >= 80 * 4 else None

    def ask_acoustid(self, params):
        params = {"client": self.settings["acoustid"], "format": "json", **params}
        if self.settings["acoustid_user"]:           # od 1.01.2027 obowiązkowy także przy rozpoznawaniu
            params["user"] = self.settings["acoustid_user"]
        body = urllib.parse.urlencode(params).encode()
        with self.acoustid_slot:                     # limit to 3 zapytania na sekundę
            if self.stop.is_set():
                raise Stopped
            try:
                with urllib.request.urlopen(urllib.request.Request("https://api.acoustid.org/v2/lookup", body, UA),
                                            timeout=20) as r:
                    return json.loads(r.read(5_000_000))
            except urllib.error.HTTPError as e:
                try:
                    err = json.loads(e.read(100_000))["error"]
                    msg, code = str(err["message"]), err.get("code")
                except (OSError, ValueError, KeyError, TypeError, AttributeError):
                    msg, code = tr("błąd {}", e.code), None
                low = msg.lower()
                if code == 21 or "user_key_required" in low:
                    msg = tr("brakuje klucza użytkownika – dodaj go w Ustawieniach")
                elif "api key" in low and "user" in low:
                    msg = tr("serwer nie przyjął klucza użytkownika ({})", msg)
                elif "api key" in low:
                    msg = tr("serwer nie przyjął klucza aplikacji ({})", msg)
                raise AppError("AcoustID: " + msg)
            except (OSError, ValueError) as e:
                raise AppError(tr("AcoustID: brak odpowiedzi ({})", e))
            finally:
                self.stop.wait(0.4)

    def acoustid(self, path, dur, step):
        step(35, tr("Rozpoznaję przez AcoustID"))
        if not dur:
            return None
        best = None
        for res in self.ask_acoustid({
                "duration": round(dur), "fingerprint": self.fingerprint(path),
                "meta": "recordings sources"}).get("results") or []:
            if (res.get("score") or 0) < 0.8:
                continue
            for rec in res.get("recordings") or []:
                if rec.get("title"):
                    # to samo nagranie bywa wpisane kilka razy – wygrywa najczęściej zgłaszane
                    key = (round(res["score"], 1), rec.get("sources") or 0)
                    if best is None or key > best[0]:
                        best = key, rec
        if not best:
            return None
        artist = "".join((a.get("name") or "") + (a.get("joinphrase") or "") for a in best[1].get("artists") or [])
        return {"title": best[1]["title"], "artist": artist}

    def recognize(self, path, dur, step):
        """(utwór albo None, opis, czy zabrakło limitu). Najpierw AcoustID (oficjalny, bez ciasnych limitów), potem Shazam."""
        notes, limited = [], False
        services = [("Shazam", self.shazam)]
        if self.settings.get("acoustid"):
            services.insert(0, ("AcoustID", self.acoustid))
        for name, ask in services:
            try:
                song = ask(path, dur, step)
            except AppError as e:
                notes.append(str(e))
                limited = limited or isinstance(e, LimitError)
                continue
            if song:
                song["src"] = name
                return song, f"{name}: {song_name(song)}", False
            notes.append(tr("{} nie rozpoznał", name))
        return None, "\n".join(notes), limited

    # --- całość dla jednego pliku
    def process(self, path, step, opts, *args, **kw):
        """Jak _process, tylko zapamiętuje nazwę i tagi sprzed zmian."""
        seen = {}
        res = self._process(path, step, {**opts, "seen": seen}, *args, **kw)
        if seen.get("signs"):
            note = tr("naprawione polskie znaki w tagach")
            res["how"] = "\n".join(x for x in (res.get("how"), note) if x)
            if res["state"] == "has":                    # okładka bez zmian, ale plik został poprawiony
                res["state"] = "done"
            res.setdefault("path", path)
        new = res.get("path")
        if self.history and new and "tags" in seen and (res["state"] == "done" or seen.get("signs") or new != path):
            old = seen["tags"]
            try:
                now = self.read_mp3(new)["tags"]
            except (AppError, Stopped):
                now = {}
            if new != path or any((old.get(k) or "") != (now.get(k) or "") for k in ("title", "artist")):
                self.history.add(path, new, old)
                res["log"] = tr("tagi: ") + " => ".join(f"{t.get('artist') or tr('(brak)')} – {t.get('title') or tr('(brak)')}" for t in (old, now))
        return res

    def restore(self, path):
        """Przywraca nazwę i tagi sprzed zmian. Zwraca nową ścieżkę."""
        old = self.history.get(path) if self.history else None
        if not old:
            raise AppError(tr("Nie mam zapisanej starej nazwy tego pliku"))
        now = self.read_mp3(path)["tags"]
        tags = {k: old[k] for k in ("title", "artist") if (now.get(k) or "") != old[k]}
        if tags:
            self.embed(path, None, tags, lambda _p, _t: None)
        dst = os.path.join(os.path.dirname(path), old["name"])
        if dst != path:
            if os.path.exists(dst) and os.path.normcase(dst) != os.path.normcase(path):
                raise AppError(tr("Tagi przywrócone, ale plik „{}” już jest w folderze", old['name']))
            os.rename(path, dst)
        self.history.forget(path)
        return dst

    def _process(self, path, step, opts, pick=None, on_cover=lambda has: None, cands=None,
                commit=lambda: None):
        """Zwraca dict: state = done | has | choose, how, path, candidates, song.
        pick = ręczny wybór: {'url', 'title', 'channel', 'song'}.
        state = later: trzeba rozpoznać utwór; wywołaj jeszcze raz z cands=wynik['candidates']."""
        tmp = tempfile.mkdtemp(prefix="coverme_")
        try:
            step(5, tr("Czytam tagi"))
            if not os.path.isfile(path):
                raise AppError(tr("Pliku już nie ma"))
            info = self.read_mp3(path)
            tags, dur = info["tags"], info["duration"]
            if "seen" in opts:
                opts["seen"]["tags"] = dict(tags)
            if not is_flac(path):
                fixed = fix_signs(tags, base_name(path))
                new = {k: v for k, v in fixed.items() if v != tags.get(k)}
                if new and opts["titles"]:
                    commit()
                    self.embed(path, None, new, step)
                    if "seen" in opts:
                        opts["seen"]["signs"] = True
                tags = info["tags"] = fixed
            on_cover(info["cover"])
            link = self._from_tags(tags)
            name = base_name(path)
            strange = other_edition(tags.get("title"), name) if info["official"] and not info["own"] and not is_flac(path) else []
            plain = {**tags, "title": plain_edition(tags["title"], name)} if strange else tags
            info["tags"] = plain                          # szukanie i porównania bez „(Remastered 2009)”
            # okładki, która już jest, nie ściąga drugi raz; opts["replace"] to tryb wymuszony
            keep = info["cover"] and not pick and not opts["replace"]
            stem = os.path.splitext(os.path.basename(path))[0]
            extra, img = [], None
            exact = bool(pick and pick.get("exact"))      # „dokładnie z tego filmu”
            if is_flac(path) and not pick:                # płyty: sama okładka, bez grzebania w tagach i nazwach
                if info["cover"] and not opts["replace"] and (info["official"] or not opts["upgrade"]):
                    return {"state": "has", "complete": True}
                img = self.try_official(step, tmp, path, info, None, extra)
                if img:
                    commit()
                    self.embed(path, img, {}, step, True)
                    on_cover(True)
                    return {"state": "done", "how": "\n".join(extra), "path": path}
                if info["cover"]:
                    return {"state": "has", "complete": True}
                if extra:                                 # Deezer nie odpowiedział: „Ponów nieudane”, a nie ręczny wybór
                    raise AppError(extra[0])
                return {"state": "choose", "duration": dur, "candidates": rank_candidates(
                    self.search(self.query(stem, tags)), stem, info), "song": None,
                    "how": tr("Nie ma pewnej oficjalnej okładki")}
            if keep and opts["official"] and opts["upgrade"] and (not info["official"] or strange):
                img = self.try_official(step, tmp, path, info, None, extra)
                if img and strange and info.get("off") and other_edition(info["off"]["title"], name):
                    img, extra = None, []                # Deezer ma tylko inne wydanie: zostaje obecna okładka
                    info["off"] = None
                if img and (not opts["fill"] or (link and tags.get("title"))):
                    commit()
                    self.embed(path, img, self.better_tags(path, tags, info.get("off"), opts, extra, plain), step, True)
                    path = self.tidy(path, plain, info.get("off"), opts, extra)
                    return {"state": "done", "how": "\n".join(extra), "path": path}
            if keep and strange and opts["titles"]:       # bez zamiany okładek poprawia sam tytuł
                title = plain_edition(tags["title"], name)
                if title != tags["title"]:
                    commit()
                    self.embed(path, None, {"title": title}, step)
                    path = self.tidy(path, tags, None, opts, extra)
                    return {"state": "done", "path": path, "how": "\n".join([tr("tytuł bez dopisku wydania: ") + title] + extra)}
            if keep and link and opts["titles"] and not info["official"]:
                new = self.put_back(path, tags, link, dur, step)
                if new:
                    commit()
                    self.embed(path, None, new, step)
                    return {"state": "done", "path": path, "how": tr("tagi były na odwrót, teraz: {} – {}", new['artist'], new['title'])}
            if keep and (not opts["fill"] or (link and tags.get("title"))):
                fixed = self.fix_artist(path, stem, tags, link, dur, opts, step, commit)
                if fixed:
                    return fixed
                if link and opts["titles"] and not is_flac(path):     # okładka zostaje, ale tagi mogą być do poprawy
                    where, a = cut(fold(name)) or fold(name), tags.get("artist") or ""
                    done = info["official"] and a and (cut(fold(a)) or fold(a)) in where and not name_pair(tags.get("title") or "", {})
                    if not done:                         # tagi z Deezera są już dobre
                        step(35, tr("Sprawdzam tagi"))
                        want = clean_tags(tags, name, order_ok=lambda x, y: self.order_ok(x, y, False), safe=opts.get("safe", True))
                        want = {k: v for k, v in want.items() if v and v != tags.get(k)}
                        if want:
                            commit()
                            self.embed(path, None, want, step)
                            tags = {**tags, **want}
                            extra.append(tr("poprawione tagi: ") + " – ".join(x for x in (tags.get("artist"), tags.get("title")) if x))
                if link and opts["rename"]:
                    off, name = None, base_name(path)
                    if not re.search(r"\s[-–—]\s", nice_name(name, tags) or name) and opts["official"]:
                        step(40, tr("Szukam wykonawcy"))         # „My Heart Will Go On”: tytuł bez wykonawcy
                        try:
                            off = self.official_cover(song_guesses(None, "", "", tags, name), dur)
                        except AppError:
                            pass
                    commit()
                    new = self.tidy(path, tags, off, opts, extra)
                    path = new
                if extra:
                    return {"state": "done", "how": "\n".join(extra), "path": path}
                return {"state": "has", "complete": bool(link and tags.get("title"))}
            if pick:
                meta, how = dict(pick), tr("wybrane ręcznie")
            elif link:
                meta, how = {"url": link}, tr("link zapisany w pliku")
            elif cands is not None:
                meta, how = None, ""
            else:
                step(15, tr("Sprawdzam nazwę pliku"))
                meta, how = self.id_from_name(stem), tr("ID w nazwie pliku")
            if not meta:
                res = self.find(path, stem, info, opts, step, cands)
                if "url" not in res:
                    if res.get("state") == "later" or res.get("limited"):
                        return {"state": "choose", "duration": dur, **res}
                    song = res.get("song")
                    if not img and opts["official"] and not keep:    # filmu nie ma, ale oficjalna okładka może być
                        img = self.try_official(step, tmp, path, info, {"song": None if song and song.get("doubt") else song}, extra)
                    if img:
                        commit()
                        self.embed(path, img, self.better_tags(path, tags, info.get("off"), opts, extra, plain), step, True)
                        on_cover(True)
                        return {"state": "done", "how": "\n".join(extra + [tr("filmu nie znalazłem, więc bez linku")]), "path": path}
                    if info["cover"]:                    # ma okładkę, a nic pewnego nie ma: zostaje, bez pytania
                        commit()
                        notes = [tr("Nie znalazłem, ale plik miał już okładkę, więc zostaje")] + ([res["how"]] if res.get("how") else [])
                        path = self.tidy(path, tags, None, opts, notes)
                        return {"state": "has", "kept": True, "renamed": tr("nowa nazwa") in notes, "how": "\n".join(notes), "path": path}
                    return {"state": "choose", "duration": dur, **res}
                meta, how = res, res["how"]

            if opts["titles"] and not meta.get("title") and (pick or not tags.get("title")) and youtube_id(meta["url"]):
                step(45, tr("Sprawdzam tytuł"))
                try:
                    meta.update(self.video_info(meta["url"]))
                except (OSError, ValueError):
                    pass
            song = meta.get("song")
            if song and meta.get("title") and not song_matches(song, meta["title"], meta.get("channel", "")):
                meta["song"] = None                 # wybrano inny film niż rozpoznany utwór
            if meta.get("channel") and not channel_artist(meta["channel"]) and not meta.get("song"):
                step(48, tr("Szukam wykonawcy"))
                meta["channel"] = self.find_artist(path, meta.get("title") or "", meta["url"], dur)
                if meta["channel"]:
                    meta["channel"] += " - Topic"        # pewny wykonawca, nie nazwa zwykłego kanału
            changes = {} if is_flac(path) else new_tags(tags, meta, opts["titles"])
            film = changes.get("title") or meta.get("title") or ""      # z tego powstaje nazwa pliku
            if not keep and not img and opts["official"] and not exact:
                img = self.try_official(step, tmp, path, info, meta, extra)
            png = img
            if not img and not keep and (pick or not info["official"]):      # oficjalnej nie zamienia na tę z YouTube
                try:
                    png = self.fetch_cover(meta["url"], tmp, step)
                except AppError as e:
                    if pick or not info["cover"]:
                        raise
                    extra.append(tr("obecna okładka zostaje ({})", e))     # np. film skasowany z YouTube
            if opts["titles"] and not is_flac(path):
                name, off = film or base_name(path), info.get("off")
                want = clean_tags(plain, name, meta.get("channel") or "", meta.get("song"), off, self.order_ok, opts.get("safe", True))
                if link and not off:
                    want = self.put_back(path, tags, link, dur, step) or want
                if not want.get("artist") and film and bare_title(film, ""):       # sam tytuł: kto to wykonuje?
                    step(68, tr("Szukam wykonawcy"))
                    artist = self.find_artist(path, film, meta["url"], dur)
                    if artist:
                        meta["channel"] = artist + " - Topic"
                        want = clean_tags(tags, name, meta["channel"], safe=opts.get("safe", True))
                for k in ("title", "artist"):
                    changes.pop(k, None)
                    if want.get(k) and want[k] != tags.get(k):
                        changes[k] = want[k]
                if not want and film and not tags.get("title"):
                    changes["title"] = strip_junk(film)              # lepszy tytuł filmu niż żaden, ale kanału nie wpisuje
            commit()                                # od tego miejsca nie da się już przerwać
            if png or changes:
                self.embed(path, png, changes, step, bool(img))
            on_cover(True)
            notes = [how] + extra + ([tr("okładka z YouTube")] if png and not img else [])
            if "title" in changes:
                notes.append(tr("tytuł: ") + changes["title"])
            if "artist" in changes:
                notes.append(tr("wykonawca: ") + changes["artist"])
            if "purl" in changes:
                notes.append(tr("dopisany link"))
            if opts["rename"] and not is_flac(path):
                title = song_name(meta["song"]) if meta.get("song") else film   # tylko tytuł ustalony teraz; poprawionych nazw nie rusza
                step(97, tr("Zmieniam nazwę"))
                channel = channel_artist(meta.get("channel"))
                if title and not meta.get("song") and bare_title(title, channel):
                    known = channel and ((meta.get("channel") or "").endswith(" - Topic")
                                         or (cut(channel) and cut(channel) in cut(stem)))
                    artist = channel if known else self.find_artist(path, title, meta["url"], dur)
                    if artist and bare_title(title, artist):
                        title = f"{artist} - {title}"
                if not title:                            # film był już znany, więc nazwa z tagów
                    path = self.tidy(path, tags, info.get("off"), opts, notes)
                else:                                    # „cypress hill whats your number” z YouTube: ta sama reguła co w okienku „Zmień nazwę”
                    title = nice_name(title, {**tags, **changes}, info.get("off")) or title
                try:
                    path = rename_file(path, title)
                except OSError as e:
                    notes.append(tr("nazwa bez zmian ({})", e.strerror or e))
            return {"state": "done", "how": "\n".join(notes), "path": path}
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    @staticmethod
    def better_tags(path, tags, off, opts, notes, plain=None):
        """Co zmienić w tagach przy pewnym trafieniu w Deezerze."""
        if not opts["titles"] or not off:
            return {}
        new = {k: v for k, v in clean_tags(plain or tags, base_name(path), off=off, safe=opts.get("safe", True)).items() if v and v != tags.get(k)}
        if new:
            notes.append(tr("tagi: ") + " – ".join(x for x in (new.get("artist") or tags.get("artist"), new.get("title") or tags.get("title")) if x))
        return new

    def tidy(self, path, tags, off, opts, notes, step=lambda _p, _t: None):
        """Poprawia brzydką nazwę („02 - breathe”) pliku, który ma już link i tagi. Zwraca aktualną ścieżkę."""
        want = nice_name(base_name(path), tags, off) if opts["rename"] else ""
        if not want or file_name(want) == base_name(path):
            return path
        try:
            new = rename_file(path, want)
        except OSError as e:
            notes.append(tr("nazwa bez zmian ({})", e.strerror or e))
            return path
        notes.append(tr("nowa nazwa"))
        if opts["titles"] and not is_flac(new):              # tagi mają mówić to samo co nazwa
            try:
                fresh = self.read_mp3(new)["tags"]
                self.write_tags(new, fresh, clean_tags(fresh, base_name(new), off=off, order_ok=self.order_ok, safe=opts.get("safe", True)), step)
            except AppError as e:
                notes.append(tr("tagi bez zmian ({})", e))
        return new

    def write_tags(self, path, old, want, step=lambda _p, _t: None):
        new = {k: v for k, v in want.items() if v and v != old.get(k)}
        if new:
            self.embed(path, None, new, step)
        return new

    def fix_artist(self, path, stem, tags, link, dur, opts, step, commit):
        """Gotowy już plik: dopisuje wykonawcę do nazwy z gołym tytułem i usuwa błędne „Release”."""
        title, old = tags.get("title") or "", tags.get("artist") or ""
        wrong = norm(old) in GENERIC
        name = base_name(path)
        m = re.match(r"(?:Release|Various Artists) - (.+)", name)
        if m and cut(m[1]) == cut(title):
            name, wrong = m[1], True
        elif cut(name) != cut(title):
            return None
        if not link or not (wrong or opts["rename"]) or not (wrong or bare_title(title, old)):
            return None
        step(40, tr("Szukam wykonawcy"))
        artist = self.find_artist(path, title, link, dur)
        retag = bool(artist) and wrong and opts["titles"]
        want = f"{artist} - {title}" if artist and bare_title(title, artist) else name
        rename = opts["rename"] and file_name(want) != base_name(path)
        if not retag and not rename:
            return None
        commit()
        if retag:
            self.embed(path, None, {"artist": artist}, step)
        if rename:
            try:
                path = rename_file(path, want)
            except OSError as e:
                raise AppError(tr("Nazwa bez zmian: {}", e.strerror or e))
        return {"state": "done", "path": path,
                "how": tr("dopisany wykonawca: {}", artist) if artist else tr("usunięte „Release” z nazwy")}

    def find(self, path, stem, info, opts, step, cands):
        """Meta filmu (z 'url'), gdy jest pewność; inaczej {'candidates', 'song', 'how'} do wyboru."""
        def found(c, how, song=None):
            return {"url": "https://www.youtube.com/watch?v=" + c["id"], "title": c["title"],
                    "channel": c["channel"], "song": song, "how": how + c["title"]}
        song, note, limited, dur = None, "", False, info["duration"]
        first = cands is None
        if first:
            step(25, tr("Szukam w YouTube"))
            cands = rank_candidates(self.search(self.query(stem, info["tags"])), stem, info)
            if cands and cands[0]["sure"]:
                return found(cands[0], tr("znalezione: "))
            if info["cover"] and not opts["replace"]:
                step(32, tr("Porównuję z okładką w pliku"))
                same = self.match_by_cover(path, info, cands)
                if same:
                    return found(same, tr("po okładce, która już była: "))
        if first and opts["shazam"] and dur and dur <= SHAZAM_MAX:
            return {"state": "later", "candidates": cands, "duration": dur}
        if not first:      # w długich audycjach złapałby tylko podkład
            try:
                song, note, limited = self.recognize(path, dur, step)
                if song:
                    step(48, tr("Szukam rozpoznanego utworu"))
                    more = self.search(song_name(song))
                    ids = {c["id"] for c in more}
                    cands = rank_for_song(more + [c for c in cands if c["id"] not in ids], song, dur)
                    names = [stem] + ([info["tags"]["title"]] if info["tags"].get("title") else [])
                    if all(name_says_other(n, song) for n in names):
                        note += tr("\nNazwa pliku mówi co innego, więc sprawdź")
                        song["doubt"] = True
                    elif min((other_version(n, song["title"]) for n in names), key=len):
                        note += tr("\nTo może być inna wersja, więc sprawdź")
                        song["doubt"] = True
                    elif cands and cands[0]["sure"]:
                        return found(cands[0], note + tr("\nfilm: "), song)
            except AppError as e:
                note += "\n" + str(e)
        return {"candidates": cands, "song": song, "how": note, "limited": limited}

    @staticmethod
    def _from_tags(tags):
        for key in ("purl", "comment", "woas", "waos"):
            v = (tags.get(key) or "").strip()
            vid = youtube_id(v)
            if vid:
                return "https://www.youtube.com/watch?v=" + vid
            if key == "purl" and re.fullmatch(r"https?://\S+", v):
                return v                       # np. SoundCloud – poradzi sobie yt-dlp
        return None

    @staticmethod
    def query(stem, tags):
        q = re.sub(r"\s+", " ", unicodedata.normalize("NFKC", tidy_name(stem).replace("⧸", " ").replace("_", " "))).strip()
        artist = tags.get("artist") or ""
        if artist and len(artist) < 60 and norm(artist) not in norm(q):
            q += " " + artist
        return q[:200]

    def preview(self, tmp, width, path=None, vid=None):
        """PNG do podglądu: okładka z pliku albo miniaturka filmu."""
        dst = os.path.join(tmp, uuid.uuid4().hex + ".png")
        scale = ("-vf", f"scale={width}:{width}:force_original_aspect_ratio=decrease")
        if path:
            rc, _o, _e = self.run([self.need("ffmpeg"), "-y", "-v", "error", "-i", "file:" + path, "-map", "0:v:0",
                                   "-frames:v", "1", *scale, "-f", "image2", "-c:v", "png", "-update", "1", "file:" + dst])
            return dst if rc == 0 and os.path.isfile(dst) else None
        src = dst + ".jpg"
        with open(src, "wb") as f:
            f.write(self.http(f"https://i.ytimg.com/vi/{vid}/mqdefault.jpg"))
        self.to_png(src, dst, scale)
        return dst


# ------------------------------------------------------------------ wygląd

def button(parent, text, command, primary=False, size=10):
    """Przycisk z tłem i ramką, żeby było widać, że to przycisk. b.on = True: wciśnięty (przełącznik widoku)."""
    b = tk.Button(parent, text=text, command=command, relief="flat", bd=0, cursor="hand2", pady=4, padx=12, highlightthickness=1,
                  font=(FONT, size, "bold" if primary else "normal"))
    b.on = False

    def look(hover=False):
        off, strong = b["state"] == "disabled", primary or b.on
        bg, hov, fg = (C_ACCENT, C_ACCENT_H, C_ACCENT_FG) if strong else (C_BTN, C_BTN_H, C_TEXT)
        if off:
            bg = parent["bg"]
        b.configure(bg=hov if hover and not off else bg, fg=fg, activebackground=hov, activeforeground=fg, disabledforeground=C_DIS,
                    highlightbackground=bg if strong and not off else C_LINE, highlightcolor=C_ACCENT, cursor="arrow" if off else "hand2")
    b.look = look
    plain = b.configure

    def configure(cnf=None, **kw):
        out = plain(cnf, **kw)
        if "state" in kw:
            look()
        return out
    b.configure = b.config = configure
    b.bind("<Enter>", lambda _e: look(True))
    b.bind("<Leave>", lambda _e: look())
    look()
    return b


def check(parent, text, var, command=None, size=10):
    return tk.Checkbutton(parent, text=text, variable=var, command=command or (lambda: None), bg=parent["bg"],
                          fg=C_TEXT, selectcolor=C_INPUT, anchor="w", activebackground=parent["bg"],
                          activeforeground=C_TEXT, highlightthickness=0, bd=0, font=(FONT, size), cursor="hand2")


def label(parent, text="", color=None, size=10, bold=False, **kw):
    return tk.Label(parent, text=text, fg=color or C_TEXT, bg=parent["bg"], anchor="w", justify="left",
                    font=(FONT, size, "bold" if bold else "normal"), **kw)


def dark_title(win):
    if not WIN:
        return
    try:
        import ctypes
        win.update_idletasks()
        v = ctypes.c_int(THEME["code"] == "dark")
        ctypes.windll.dwmapi.DwmSetWindowAttribute(
            ctypes.c_void_p(ctypes.windll.user32.GetParent(win.winfo_id())), 20, ctypes.byref(v), 4)
    except Exception:
        pass


def system_theme():
    if WIN:
        try:
            import winreg
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize") as k:
                return "light" if winreg.QueryValueEx(k, "AppsUseLightTheme")[0] else "dark"
        except OSError:
            pass
    return "light"


def quick_cover(path):
    """Czy w pliku jest okładka: True, False albo None, gdy z nagłówka nie wiadomo. Bez ffmpeg, czyta tylko opisy ramek."""
    try:
        with open(path, "rb") as f:
            head = f.read(10)
            if head[:4] == b"fLaC":
                f.seek(4)
                while True:
                    h = f.read(4)
                    if len(h) < 4:
                        return None
                    if h[0] & 0x7F == 6:
                        return True
                    if h[0] & 0x80:
                        return False
                    f.seek(int.from_bytes(h[1:], "big"), 1)
            if head[:3] != b"ID3":
                return False if head[:1] == b"\xff" else None
            ver, flags = head[3], head[5]

            def seven(b):
                return b[0] << 21 | b[1] << 14 | b[2] << 7 | b[3]
            end = 10 + seven(head[6:10])
            if flags & 0x40 or ver not in (2, 3, 4):     # rozszerzony nagłówek: rzadkość
                return None
            n, name = (6, 3) if ver == 2 else (10, 4)
            while f.tell() + n <= end:
                h = f.read(n)
                if not h[:name].strip(b"\0"):
                    return False
                if h[:name] in (b"APIC", b"PIC"):
                    return True
                if not h[:name].isalnum():
                    return None
                size = int.from_bytes(h[3:6], "big") if ver == 2 else seven(h[4:8]) if ver == 4 else int.from_bytes(h[4:8], "big")
                f.seek(size, 1)
            return False
    except OSError:
        return None


def split_name(path):
    """(wykonawca, tytuł) z nazwy pliku."""
    name = os.path.splitext(os.path.basename(path))[0]
    a, sep, t = name.partition(" - ")
    return (a.strip(), t.strip()) if sep and a.strip() and t.strip() else ("", name)


def banner(parent):
    try:
        img = tk.PhotoImage(file=resource_path("created.png"))
    except tk.TclError:
        return None
    if img.width() > 450:
        img = img.subsample(2)
    w, h = img.width(), img.height()
    c = tk.Canvas(parent, width=w, height=h, highlightthickness=0, bd=0, cursor="hand2", bg=C_BG)
    c.create_image(0, 0, image=img, anchor="nw")
    c.image = img
    for tag, x0, x1 in (("L", 0, w // 2), ("R", w // 2, w)):
        c.create_rectangle(x0, 0, x1, h, fill="white", stipple="gray25", outline="", state="hidden", tags=tag)

    def show(side):
        for tag in "LR":
            c.itemconfigure(tag, state="normal" if tag == side else "hidden")
    c.bind("<Motion>", lambda e: show("L" if e.x < w // 2 else "R"))
    c.bind("<Leave>", lambda _e: show(None))
    c.bind("<Button-1>", lambda e: webbrowser.open(FB_URL if e.x < w // 2 else GH_URL))
    return c


class Item:
    __slots__ = ("path", "state", "pct", "text", "how", "candidates", "duration", "gen",
                 "cover", "pick", "song", "limited", "lock", "saving", "manual", "mtime")

    def __init__(self, path):
        self.path, self.state, self.pct, self.text = path, "new", 0, tr("Czeka na Start")
        self.how, self.candidates, self.duration, self.gen = "", None, None, 0
        self.cover, self.pick, self.song, self.limited = None, None, None, False
        self.lock, self.saving, self.manual = threading.Lock(), False, False
        try:
            self.mtime = os.path.getmtime(path)
        except OSError:
            self.mtime = 0

    def values(self):
        return self.text, time.strftime("%d.%m.%Y", time.localtime(self.mtime)) if self.mtime else "", f"{self.pct}%" if self.pct else ""


class Popup(tk.Toplevel):
    """Menu pod prawym klikiem. Własne, bo systemowe rysuje w Tk nieaktywne pozycje z cieniem, jakby były rozmyte.
    Pozycje: (znak ikony, kolor ikony, napis, skrót, funkcja) albo None jako kreska. Ikony są z czcionki Windowsa,
    a gdy jej nie ma, menu jest bez nich. Tego, czego nie da się zrobić, po prostu nie ma."""

    def __init__(self, app, x, y, entries):
        super().__init__(app.root, bg=C_LINE)
        self.withdraw()
        self.overrideredirect(True)
        self.rows, self.cur, self.done = [], -1, False
        box = tk.Frame(self, bg=C_INPUT)
        box.pack(padx=1, pady=1, ipady=app.px(4))
        box.columnconfigure(1, weight=1)
        fonts = tkfont.families(self)
        icons = next((f for f in ("Segoe Fluent Icons", "Segoe MDL2 Assets") if f in fonts), "")
        for n, entry in enumerate(entries):
            if not entry:
                tk.Frame(box, bg=C_RULE, height=1).grid(row=n, column=0, columnspan=3, sticky="ew", pady=app.px(5))
                continue
            sign, color, text, key, cmd = entry
            cells = [tk.Label(box, text=t, bg=C_INPUT, fg=fg, font=(f, 11), anchor=side, padx=0, pady=app.px(5), cursor="hand2")
                     for t, fg, f, side in ((sign if icons else "", color, icons or FONT, "center"), (text, C_TEXT, FONT, "w"), (key, C_MUTED, FONT, "e"))]
            cells[0].configure(padx=app.px(12) if icons else app.px(6))
            cells[1].configure(padx=app.px(2))
            cells[2].configure(padx=app.px(16))
            for c, w in enumerate(cells):
                w.grid(row=n, column=c, sticky="nsew")
                w.bind("<Enter>", lambda _e, i=len(self.rows): self.mark(i))
                w.bind("<ButtonRelease-1>", lambda _e, i=len(self.rows): self.run(i))
            self.rows.append((cells, cmd, color))
        self.update_idletasks()
        r, w, h = app.root, self.winfo_reqwidth(), self.winfo_reqheight()
        if x + w > r.winfo_rootx() + r.winfo_width():
            x = max(r.winfo_rootx(), x - w)
        y = max(r.winfo_rooty(), min(y, r.winfo_rooty() + r.winfo_height() - h))
        self.geometry(f"+{x}+{y}")
        self.deiconify()
        self.lift()
        for key in ("<Button-1>", "<Button-2>", "<Button-3>"):
            self.bind(key, self.outside)
        self.bind("<Escape>", lambda _e: self.close())
        self.bind("<Up>", lambda _e: self.mark((self.cur - 1) % len(self.rows)))
        self.bind("<Down>", lambda _e: self.mark((self.cur + 1) % len(self.rows)))
        self.bind("<Return>", lambda _e: self.run(self.cur))
        self.bind("<FocusOut>", lambda e: e.widget is self and self.close())
        self.back = app.root.focus_get()
        try:
            self.wait_visibility()
            self.grab_set()                              # klik gdziekolwiek obok zamyka menu
        except tk.TclError:
            pass
        self.focus_force()

    def mark(self, i):
        for n, (cells, _cmd, color) in enumerate(self.rows):
            for w, fg in zip(cells, (color, C_TEXT, C_MUTED)):
                w.configure(bg=C_SEL if n == i else C_INPUT, fg=C_SEL_FG if n == i else fg)
        self.cur = i

    def outside(self, e):
        if not (0 <= e.x_root - self.winfo_rootx() < self.winfo_width() and 0 <= e.y_root - self.winfo_rooty() < self.winfo_height()):
            self.close()

    def close(self):
        if self.done:
            return
        self.done = True
        self.grab_release()
        self.destroy()
        if self.back:
            try:
                self.back.focus_set()
            except tk.TclError:
                pass

    def run(self, i):
        if 0 <= i < len(self.rows) and not self.done:
            self.close()
            self.rows[i][1]()


class Grid(tk.Canvas):
    """Okładki jak płyty na półce. Sama niczego nie pamięta: kolejność, filtr i zaznaczenie bierze z listy (app.tree).
    Rysuje tylko to, co widać, więc tysiące plików jej nie spowalniają."""
    KEEP = 400                                       # tyle miniaturek trzyma w pamięci

    def __init__(self, parent, app):
        super().__init__(parent, bg=C_BG, highlightthickness=0, bd=0, takefocus=1)
        self.app, self.size, self.gap = app, app.px(152), app.px(16)
        self.f_title, self.f_text = tkfont.Font(font=(FONT, 11, "bold")), tkfont.Font(font=(FONT, 10))
        self.cell_h = self.size + 2 * self.f_title.metrics("linespace") + self.f_text.metrics("linespace") + app.px(26)
        self.top, self.cols, self.ids, self.job, self.anchor = 0, 1, (), None, None
        self.thumbs, self.stamp, self.short, self.lines = {}, {}, {}, {}
        self.want, self.busy, self.cond = [], set(), threading.Condition()
        self.scroll = None
        self.bind("<Configure>", lambda _e: self.later())
        self.bind("<Button-1>", self.click)
        self.bind("<MouseWheel>", lambda e: self.move_by(-e.delta / 120 * self.cell_h / 2))
        self.bind("<Button-4>", lambda _e: self.move_by(-self.cell_h / 2))
        self.bind("<Button-5>", lambda _e: self.move_by(self.cell_h / 2))
        for key, step in (("Left", -1), ("Right", 1), ("Up", "-row"), ("Down", "+row"), ("Prior", "-page"), ("Next", "+page"),
                          ("Home", "home"), ("End", "end")):
            self.bind(f"<{key}>", lambda _e, k=step: self.go(k))
        for _ in range(3):
            threading.Thread(target=self.load, daemon=True).start()

    # --- przewijanie
    def height(self):
        return -(-len(self.ids) // self.cols) * self.cell_h + self.app.px(8)

    def move_by(self, dy):
        self.top += int(dy)
        self.draw()

    def yview(self, what, n, unit=""):
        if what == "moveto":
            self.top = int(float(n) * self.height())
        else:
            self.top += int(n) * (self.winfo_height() if unit == "pages" else self.cell_h // 3)
        self.draw()

    def see(self, iid):
        self.measure()
        if iid in self.ids:
            y = self.ids.index(iid) // self.cols * self.cell_h
            self.top = min(y, max(self.top, y + self.cell_h + self.app.px(8) - self.winfo_height()))
            self.later()

    # --- mysz i klawiatura
    def at(self, x, y):
        w = self.step()
        c, r = int(x // w), int((y + self.top) // self.cell_h)
        n = r * self.cols + c
        return self.ids[n] if 0 <= c < self.cols and 0 <= n < len(self.ids) and x % w <= self.size + self.gap else ""

    def click(self, e):
        self.focus_set()
        tree, iid = self.app.tree, self.at(e.x, e.y)
        if not iid:
            return
        if e.state & 0x1 and self.anchor in self.ids:
            a, b = sorted((self.ids.index(self.anchor), self.ids.index(iid)))
            tree.selection_set(self.ids[a:b + 1])
        elif e.state & 0x4:
            tree.selection_toggle(iid)
            self.anchor = iid
        else:
            tree.selection_set(iid)
            self.anchor = iid
        tree.focus(iid)

    def go(self, step):
        if not self.ids:
            return "break"
        tree, page = self.app.tree, max(1, self.winfo_height() // self.cell_h) * self.cols
        cur = self.ids.index(tree.focus()) if tree.focus() in self.ids else -1
        n = {"-row": cur - self.cols, "+row": cur + self.cols, "-page": cur - page, "+page": cur + page,
             "home": 0, "end": len(self.ids) - 1}.get(step, cur + step if isinstance(step, int) else 0)
        if step in ("-row", "+row") and not 0 <= n < len(self.ids):
            n = cur if cur >= 0 else 0
        iid = self.ids[max(0, min(len(self.ids) - 1, n))]
        tree.selection_set(iid)
        tree.focus(iid)
        self.anchor = iid
        self.see(iid)
        return "break"

    # --- miniaturki
    def clear(self):
        self.thumbs, self.stamp, self.top, self.anchor = {}, {}, 0, None
        self.later()

    def drop(self, iid):
        """Okładka w pliku mogła się zmienić: stara zostaje na ekranie, dopóki nie wczyta się nowa."""
        self.stamp[iid] = self.stamp.get(iid, 0) + 1
        self.later()

    def load(self):
        while True:
            with self.cond:
                while not self.want:
                    self.cond.wait()
                iid, path, stamp = self.want.pop(0)
                self.busy.add((iid, stamp))
            try:
                e, n = Engine(self.app.settings), self.size
                rc, out, _err = e.run([e.need("ffmpeg"), "-v", "error", "-i", "file:" + path, "-map", "0:v:0", "-frames:v", "1", "-vf",
                                       f"scale={n}:{n}:force_original_aspect_ratio=increase,crop={n}:{n}", "-f", "image2pipe", "-c:v", "ppm", "-"],
                                      timeout=30, binary=True)
                data = out if rc == 0 and out else None
            except Exception:
                data = None
            self.app.ui.put(("call", lambda a=(iid, stamp, data): self.loaded(*a)))

    def loaded(self, iid, stamp, data):
        self.busy.discard((iid, stamp))
        if iid not in self.app.items:
            return
        try:
            img = tk.PhotoImage(data=data, format="ppm") if data else None
        except tk.TclError:
            img = None
        self.thumbs.pop(iid, None)
        self.thumbs[iid] = (stamp, img)
        self.later()

    # --- rysowanie
    def later(self):
        if not self.job and self.winfo_ismapped():
            self.job = self.after(15, self.draw)

    def step(self):
        """Szerokość jednej kolumny: wolne miejsce rozkłada się między okładki."""
        return max(self.winfo_width() / self.cols, self.size + self.gap)

    def measure(self):
        self.ids = self.app.tree.get_children()
        self.cols = max(1, self.winfo_width() // (self.size + self.gap))

    def cut(self, text, font):
        key = (text, font is self.f_title)
        if key not in self.short:
            if len(self.short) > 5000:
                self.short.clear()
            t = text
            while t and font.measure(t if t == text else t + "…") > self.size:
                t = t[:-1] if len(t) < 40 else t[:-4]
            self.short[key] = t if t == text else t.rstrip() + "…"
        return self.short[key]

    def two_lines(self, text):
        """Tytuł w najwyżej dwóch liniach, łamany między słowami."""
        if text not in self.lines:
            if len(self.lines) > 5000:
                self.lines.clear()
            words, line = text.split(), ""
            while words and self.f_title.measure(f"{line} {words[0]}".strip()) <= self.size:
                line = f"{line} {words.pop(0)}".strip()
            if not line and words:                       # jedno słowo szersze niż okładka
                line = self.cut(words.pop(0), self.f_title)
            self.lines[text] = line + ("\n" + self.cut(" ".join(words), self.f_title) if words else "")
        return self.lines[text]

    def draw(self):
        if self.job:
            self.after_cancel(self.job)
            self.job = None
        self.measure()
        w, h, k = self.winfo_width(), self.winfo_height(), self.app.px
        full = self.height()
        self.top = max(0, min(self.top, full - h))
        self.delete("all")
        if self.scroll:
            self.scroll.set(self.top / full if full > h else 0, min(1, (self.top + h) / full) if full > h else 1)
        if not self.ids:
            self.empty(w, h)
        chosen, want = set(self.app.tree.selection()), []
        first = self.top // self.cell_h * self.cols
        last = ((self.top + h) // self.cell_h + 1) * self.cols
        for n in range(first, min(last + self.cols, len(self.ids))):      # rząd na zapas, żeby był gotowy przy przewijaniu
            iid = self.ids[n]
            stamp = self.stamp.get(iid, 0)
            if self.thumbs.get(iid, (None,))[0] != stamp and (iid, stamp) not in self.busy:
                want.append((iid, self.app.items[iid].path, stamp))
            if n < last:
                self.cell(iid, int(n % self.cols * self.step()) + k(5), n // self.cols * self.cell_h - self.top + k(5), iid in chosen)
        with self.cond:
            self.want = want
            if want:
                self.cond.notify_all()
        while len(self.thumbs) > self.KEEP:              # najdawniej wczytane, których nie widać
            old = next((i for i in self.thumbs if i not in self.ids[first:last]), None)
            if old is None:
                break
            del self.thumbs[old]

    def empty(self, w, h):
        some = bool(self.app.items)
        self.create_text(w // 2, h // 2 - self.app.px(16), text=tr("Tu nic nie ma") if some else tr("Upuść tu muzykę"), fill=C_TEXT, font=(FONT, 20, "bold"))
        if not some:
            self.create_text(w // 2, h // 2 + self.app.px(22), fill=C_MUTED, font=(FONT, 10), width=w - self.app.px(40), justify="center",
                             text=tr("Pliki MP3 i FLAC albo całe foldery. Nic nie ruszy, dopóki nie klikniesz Start."))

    def cell(self, iid, x, y, chosen):
        it, n, k = self.app.items[iid], self.size, self.app.px
        stamp, img = self.thumbs.get(iid, (None, None))
        ask = it.state == "choose"
        if ask and not img:
            self.create_rectangle(x, y, x + n, y + n, fill=C_ASK, width=0)
            self.create_text(x + n // 2, y + n // 2, text="?", fill=C_ASK_FG, font=(FONT, 48, "bold"))
        elif img:
            self.create_image(x, y, image=img, anchor="nw")
        elif stamp is None or it.state == "work":
            self.create_rectangle(x, y, x + n, y + n, fill=C_EMPTY, width=0)
        else:                                            # wczytany i nie ma okładki
            self.create_rectangle(x + 1, y + 1, x + n - 1, y + n - 1, outline=C_DIS, width=2, dash=(6, 4))
        if img and ask or it.state == "error":
            self.create_rectangle(x + n - k(30), y, x + n, y + k(30), fill=C_ASK if ask else C_RED, width=0)
            self.create_text(x + n - k(15), y + k(15), text="?" if ask else "!", fill=C_ASK_FG if ask else C_BG, font=(FONT, 13, "bold"))
        if it.state in ("work", "wait") and it.pct:
            self.create_rectangle(x, y + n - k(22), x + n, y + n, fill=C_BAR, width=0)
            self.create_rectangle(x, y + n - k(22), x + (n - k(46)) * it.pct // 100, y + n, fill=C_WORK, width=0)
            self.create_text(x + n - k(6), y + n - k(11), anchor="e", text=f"{it.pct}%", fill=C_BAR_FG, font=(FONT, 10, "bold"))
        if chosen:
            self.create_rectangle(x - k(3), y - k(3), x + n + k(3), y + n + k(3), outline=C_ACCENT, width=k(5))
        artist, title = split_name(it.path)
        color = C_MUTED
        if it.state in ("done", "has", "new"):
            text = artist or it.text
        else:
            text = it.text
            color = {"choose": C_YELLOW, "error": C_RED, "stopped": C_ORANGE, "work": C_WORK}.get(it.state, C_MUTED)
        if ask and not it.song:
            text = tr("Wybierz okładkę")
        y += n + k(7)
        title = self.two_lines(title)
        self.create_text(x, y, anchor="nw", text=title, font=self.f_title, fill=C_TEXT)
        y += self.f_title.metrics("linespace") * (title.count("\n") + 1)
        self.create_text(x, y, anchor="nw", text=self.cut(text, self.f_text), font=self.f_text, fill=color)


FINISHED = ("done", "has", "choose", "error", "stopped", "skip")
IDLE = FINISHED + ("new",)             # nic się z nimi nie dzieje: skończone albo czekają na Start


def make_root():
    """(okno, czy działa przeciąganie). Bez tkinterdnd2 program działa normalnie, tylko bez przeciągania."""
    try:
        from tkinterdnd2 import TkinterDnD
        return TkinterDnD.Tk(), True
    except Exception as e:
        try:
            with open(os.path.join(appdata_dir(), "przeciaganie.log"), "w", encoding="utf-8") as f:
                f.write(f"{type(e).__name__}: {e}\n")
        except OSError:
            pass
        if tk._default_root is not None:             # nieudana próba mogła zostawić puste okno
            try:
                tk._default_root.destroy()
            except tk.TclError:
                pass
            tk._default_root = None
        return tk.Tk(), False


class App:
    def __init__(self, root, paths, sock, dnd=False):
        self.root, self.dnd = root, dnd
        self.settings = load_settings()
        self.history, self.log = History(), Log()
        self.covers = Engine.covers = OldCovers()
        self.engine = Engine(self.settings, self.history)
        self.skipped = Skipped()
        self.items, self.by_path = {}, {}
        self.jobs, self.slow, self.ui = queue.Queue(), queue.PriorityQueue(), queue.Queue()
        self.fast, self.order = queue.Queue(), itertools.count()
        self.tmp = tempfile.mkdtemp(prefix="coverme_ui_")
        self.scanning = 0
        self.last_add = -10.0
        self.nothing_found, self.probe = False, None
        self.toast = ("", 0.0)                       # krótki komunikat na dole
        self.checked = False                         # po samym sprawdzeniu dubli nowy folder zastępuje listę
        self.moved = {}                              # stara ścieżka -> nowa, po zmianach nazw
        self.busy = False
        self.prev_token = 0
        self.dialog = None
        self.closing = False
        THEME["code"] = system_theme() if self.settings["theme"] == "auto" else self.settings["theme"]
        globals().update(THEMES[THEME["code"]])
        dpi = root.winfo_fpixels("1i")
        if WIN:
            try:                                     # skala monitora, na którym otwiera się okno
                import ctypes
                root.update_idletasks()
                dpi = ctypes.windll.user32.GetDpiForWindow(ctypes.c_void_p(root.winfo_id())) or dpi
            except (AttributeError, OSError):
                pass
        zoom = self.settings["text"] / 100 if self.settings["text"] in TEXT_SIZES else 1
        self.k = max(1.0, dpi / 96) * zoom           # cały wygląd, razem z tekstem
        root.tk.call("tk", "scaling", dpi / 72 * zoom)

        root.title(f"{APP_TITLE} {APP_VERSION}")
        root.configure(bg=C_BG)
        w, h = root.winfo_screenwidth(), root.winfo_screenheight() - 90
        root.geometry(f"{min(self.px(1240), w)}x{min(self.px(820), h)}")
        root.minsize(min(self.px(1120), w), min(self.px(640), h))
        try:
            root.iconbitmap(default=resource_path("coverme.ico"))
        except tk.TclError as e:
            self.log.write("IKONA", str(e))
        self.build()
        dark_title(root)
        root.after(150, self.taskbar_icon)
        root.protocol("WM_DELETE_WINDOW", self.close)
        for _ in range(WORKERS):
            threading.Thread(target=self.worker, args=(self.jobs,), daemon=True).start()
        for _ in range(2):                           # to, co wybrane ręcznie, rusza od razu, obok całej kolejki
            threading.Thread(target=self.worker, args=(self.fast,), daemon=True).start()
        # rozpoznawanie ma własną kolejkę, żeby limity Shazama nie wstrzymywały reszty plików
        threading.Thread(target=self.worker, args=(self.slow,), daemon=True).start()
        if sock:
            threading.Thread(target=serve, args=(sock, lambda p: self.ui.put(("paths", p))), daemon=True).start()
        self.sock = sock
        if dnd:
            self.enable_drop()
        self.refresh()
        root.after(60, self.poll)
        root.after(3000, self.watch_theme)
        if paths:
            self.add(paths, True)                    # prawy klik: wiadomo, o co chodzi, więc rusza od razu

    def px(self, n):
        return int(n * self.k)

    def taskbar_icon(self):
        """Ikona na pasku zadań podana Windowsowi wprost, bo uruchomiony z PyCharma pokazywał tam piórko z Tk."""
        if not WIN or self.closing:
            return
        try:
            import ctypes
            from ctypes import wintypes
            user = ctypes.WinDLL("user32", use_last_error=True)
            user.LoadImageW.restype = wintypes.HANDLE
            user.LoadImageW.argtypes = (wintypes.HINSTANCE, wintypes.LPCWSTR, wintypes.UINT, ctypes.c_int, ctypes.c_int, wintypes.UINT)
            user.SendMessageW.restype = ctypes.c_ssize_t
            user.SendMessageW.argtypes = (wintypes.HWND, wintypes.UINT, ctypes.c_size_t, ctypes.c_void_p)
            hwnd = int(self.root.wm_frame(), 16)
            for big, metric in ((1, 11), (0, 49)):       # ICON_BIG na pasek zadań, ICON_SMALL na belkę okna
                n = user.GetSystemMetrics(metric)
                icon = user.LoadImageW(None, resource_path("coverme.ico"), 1, n, n, 0x10)      # IMAGE_ICON, LR_LOADFROMFILE
                if not icon:
                    raise ctypes.WinError(ctypes.get_last_error())
                user.SendMessageW(hwnd, 0x80, big, icon)                                       # WM_SETICON
        except Exception as e:
            self.log.write("IKONA", f"{type(e).__name__}: {e}")

    # --- okno
    def style(self):
        st = ttk.Style()
        st.theme_use("clam")
        st.configure("Treeview", background=C_CARD, fieldbackground=C_CARD, foreground=C_TEXT, borderwidth=0, rowheight=self.px(27), font=(FONT, 10))
        st.configure("Treeview.Heading", background=C_BTN, foreground=C_TEXT, relief="flat", font=(FONT, 9), padding=(4, 3))
        st.configure("Small.Treeview", rowheight=self.px(26), font=(FONT, 10))
        st.map("Treeview", background=[("selected", C_SEL)], foreground=[("selected", C_SEL_FG)])
        st.map("Treeview.Heading", background=[("active", C_BTN_H)])
        st.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])
        st.configure("Vertical.TScrollbar", background=C_BTN, troughcolor=C_BG, bordercolor=C_BG,
                     arrowcolor=C_MUTED, lightcolor=C_BTN, darkcolor=C_BTN)
        st.map("Vertical.TScrollbar", background=[("disabled", C_BG), ("active", C_BTN_H)])
        st.configure("Horizontal.TProgressbar", background=C_ACCENT, troughcolor=C_EMPTY, bordercolor=C_EMPTY,
                     lightcolor=C_ACCENT, darkcolor=C_ACCENT, thickness=self.px(10))

    def paint_tags(self):
        for tag, col in (("done", C_GREEN), ("has", C_MUTED), ("choose", C_YELLOW), ("error", C_RED), ("stopped", C_ORANGE), ("wait", C_TEXT),
                         ("new", C_TEXT), ("skip", C_DIS), ("queued", C_VIOLET), ("work", C_WORK)):
            self.tree.tag_configure(tag, foreground=col)
        self.tree.tag_configure("odd", background=C_ROW)

    def build(self):
        self.style()
        top = tk.Frame(self.root, bg=C_BG)
        top.pack(fill="x", padx=14, pady=(12, 8))
        button(top, tr("Dodaj pliki"), self.pick_files).pack(side="left", padx=(0, 6))
        button(top, tr("Dodaj folder"), self.pick_folder).pack(side="left", padx=6)
        self.b_start = button(top, tr("▶  Start: okładki"), self.start, primary=True)
        self.b_start.pack(side="left", padx=(18, 6))
        self.b_dup = button(top, tr("Sprawdź duble"), self.open_duplicates)
        self.b_dup.pack(side="left", padx=6)
        self.b_clear = button(top, tr("Wyczyść listę"), self.clear_all)
        self.b_clear.pack(side="left", padx=6)
        button(top, tr("Ustawienia"), self.open_settings).pack(side="right")
        self.b_menu = button(top, tr("Dodaj do prawego kliku"), self.install_menu)

        bottom = tk.Frame(self.root, bg=C_BG)
        bottom.pack(side="bottom", fill="x", padx=14, pady=(4, 10))
        row = tk.Frame(bottom, bg=C_BG)
        row.pack(fill="x")
        self.l_status = label(row, "", bold=True)
        self.l_status.pack(side="left", fill="x", expand=True)
        self.l_pct = label(row, "", C_ACCENT, bold=True)
        self.l_pct.pack(side="right")
        self.bar = ttk.Progressbar(bottom, maximum=100)
        self.bar.pack(fill="x", pady=(4, 8))
        row = tk.Frame(bottom, bg=C_BG)
        row.pack(fill="x")
        self.b_choose = button(row, tr("Wybierz ręcznie"), self.choose_next)
        self.b_choose.pack(side="left", padx=(0, 6))
        self.b_retry = button(row, tr("Ponów nieudane"), self.retry)
        self.b_retry.pack(side="left", padx=6)
        self.b_stop = button(row, tr("Zatrzymaj"), self.stop)
        self.b_stop.pack(side="left", padx=6)
        b = banner(row)
        if b:
            b.pack(side="right")
        www = label(row, "itguy.com.pl", C_ACCENT, 10)
        www.configure(cursor="hand2")
        www.pack(side="right", padx=(0, 14))
        www.bind("<Button-1>", lambda _e: webbrowser.open(WWW_URL))
        www.bind("<Enter>", lambda _e: www.configure(fg=C_ACCENT_H, font=(FONT, 10, "underline")))
        www.bind("<Leave>", lambda _e: www.configure(fg=C_ACCENT, font=(FONT, 10, "normal")))

        side = tk.Frame(self.root, bg=C_CARD, width=self.px(290))
        side.pack(side="right", fill="y", padx=(8, 14))
        side.pack_propagate(False)
        self.l_img = tk.Label(side, bg=C_INPUT, fg=C_MUTED, text=tr("Podgląd okładki"), font=(FONT, 9))
        holder = tk.Frame(side, bg=C_INPUT, height=self.px(270))   # oficjalne okładki są kwadratowe
        holder.pack(fill="x", padx=10, pady=10)
        holder.pack_propagate(False)
        self.l_img.pack(in_=holder, fill="both", expand=True)
        self.l_img.lift()
        self.l_name = label(side, "", bold=True, wraplength=self.px(262))
        self.l_name.pack(fill="x", padx=10)
        self.l_how = label(side, "", C_MUTED, 9, wraplength=self.px(262))
        self.l_how.pack(fill="x", padx=10, pady=(4, 10))
        self.b_use = button(side, tr("Użyj tej okładki"), self.accept_proposal, primary=True)
        self.b_change = button(side, tr("Inna okładka…"), self.choose_selected)
        self.b_change.pack(fill="x", padx=10)
        self.b_folder = button(side, tr("Pokaż w folderze"), self.show_in_folder)
        self.b_folder.pack(fill="x", padx=10, pady=6)

        left = tk.Frame(self.root, bg=C_BG)
        left.pack(side="left", fill="both", expand=True, padx=(14, 0))
        self.only, self.only_missing = "all", tk.BooleanVar(self.root, value=False)
        opts = tk.Frame(left, bg=C_BG)
        opts.pack(fill="x", pady=(0, 4))
        self.c_filter = check(opts, tr("Pokaż tylko bez okładki"), self.only_missing,
                              lambda: self.show_only("missing" if self.only_missing.get() else "all"))
        self.c_filter.pack(side="left")
        self.upgrade = tk.BooleanVar(self.root, value=self.settings["upgrade"])
        check(opts, tr("Podmieniaj obecne okładki na oficjalne, gdy są"), self.upgrade, self.save_upgrade).pack(side="right", padx=(0, 4))
        row = tk.Frame(left, bg=C_BG)
        row.pack(fill="x", pady=(0, 6))
        self.b_grid = button(row, tr("Okładki"), lambda: self.show_view("grid"))
        self.b_list = button(row, tr("Lista"), lambda: self.show_view("list"))
        self.b_grid.pack(side="right", padx=(4, 0))
        self.b_list.pack(side="right", padx=(4, 0))
        label(row, tr("Widok:"), C_MUTED).pack(side="right", padx=(14, 4))
        label(row, tr("Szukaj:"), C_MUTED).pack(side="left", padx=(4, 8))
        self.e_find = tk.Entry(row, bg=C_INPUT, fg=C_TEXT, insertbackground=C_TEXT, relief="flat", font=(FONT, 10),
                               highlightthickness=1, highlightbackground=C_LINE, highlightcolor=C_ACCENT)
        self.e_find.pack(side="left", fill="x", expand=True, ipady=4)
        self.l_found = label(row, "", C_MUTED, 9)
        self.l_found.pack(side="left", padx=(8, 0))
        self.b_unfind = button(row, "✕", self.clear_find)
        self.find_text, self.find_job, self.typed, self.typed_at = "", None, "", 0.0
        self.e_find.bind("<KeyRelease>", lambda _e: self.find_later())
        self.e_find.bind("<<Paste>>", lambda _e: self.find_later())
        self.e_find.bind("<Escape>", lambda _e: self.clear_find())
        for key in ("<Return>", "<Down>"):
            self.e_find.bind(key, lambda _e: self.to_list())
        self.root.bind("<Control-f>", lambda _e: (self.e_find.focus_set(), self.e_find.select_range(0, "end"), "break")[-1])
        mid = tk.Frame(left, bg=C_CARD)
        mid.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(mid, columns=("state", "date", "pct"), selectmode="extended")
        self.sort = None                                 # (kolumna, czy odwrotnie); None = tak, jak pliki były dodane
        for col, w, stretch in (("#0", 330, True), ("state", 255, False), ("date", 85, False), ("pct", 52, False)):
            self.tree.heading(col, anchor="w", command=lambda c=col: self.sort_by(c))
            self.tree.column(col, width=self.px(w), minwidth=self.px(40), stretch=stretch, anchor="w")
        self.scroll = ttk.Scrollbar(mid, orient="vertical")
        self.scroll.pack(side="right", fill="y")
        self.grid = Grid(mid, self)
        self.draw_heads()
        self.paint_tags()
        self.tree.bind("<<TreeviewSelect>>", lambda _e: (self.show_details(), self.grid.later()))
        for w in (self.tree, self.grid):
            w.bind("<Double-1>", lambda e: self.row_at(e) and self.choose_selected())
            w.bind("<Return>", self.accept_proposal)
            w.bind("<Button-3>", self.show_menu)
            w.bind("<Key>", self.jump)
            w.bind("<Control-a>", lambda _e: self.tree.selection_set(self.tree.get_children()))
            w.bind("<F2>", lambda _e: self.open_rename())
            w.bind("<Control-c>", lambda _e: self.copy_title())
            w.bind("<Control-t>", lambda _e: self.open_tags())
            w.bind("<Control-p>", lambda _e: self.play())
        self.show_view(self.settings["view"], False)

    # --- okładki albo lista, filtry i motyw
    def show_view(self, view, save=True):
        self.view = "list" if view == "list" else "grid"
        on, off = (self.tree, self.grid) if self.view == "list" else (self.grid, self.tree)
        off.pack_forget()
        off.configure(**({"yscrollcommand": ""} if off is self.tree else {}))
        self.grid.scroll = None
        on.pack(side="left", fill="both", expand=True)
        self.scroll.configure(command=on.yview)
        if on is self.tree:
            self.tree.configure(yscrollcommand=self.scroll.set)
        else:
            self.grid.scroll = self.scroll
        self.paint_view()
        self.root.update_idletasks()
        self.grid.later()
        if self.selected():
            self.see(self.selected())
        if save:
            self.settings["view"] = self.view
            save_settings(self.settings)
            on.focus_set()

    def paint_view(self):
        for b, v in ((self.b_grid, "grid"), (self.b_list, "list")):
            b.on = v == self.view
            b.look()

    def see(self, iid):
        self.tree.see(iid)
        self.grid.see(iid)

    def row_at(self, e):
        return self.grid.at(e.x, e.y) if e.widget is self.grid else self.tree.identify_row(e.y)

    def show_only(self, key):
        self.only = key
        self.only_missing.set(key == "missing")
        self.apply_filter()

    def hidden(self, it):
        return {"choose": it.state != "choose", "missing": it.cover is not False or it.state == "skip", "done": it.state not in ("done", "has", "skip"),
                "error": it.state not in ("error", "stopped")}.get(self.only, False)

    def watch_theme(self):
        """Przy „jak w Windowsie” program przełącza się razem z systemem."""
        if self.closing:
            return
        if self.settings["theme"] == "auto" and not self.dialog:
            self.set_theme(system_theme())
        self.root.after(3000, self.watch_theme)

    def set_theme(self, code):
        if code == THEME["code"]:
            return
        table = {old: THEMES[code][name] for name, old in THEMES[THEME["code"]].items()}
        THEME["code"] = code
        globals().update(THEMES[code])

        def walk(w):
            for opt in ("bg", "fg", "activebackground", "activeforeground", "selectcolor", "insertbackground", "highlightbackground",
                        "highlightcolor", "disabledforeground"):
                try:
                    new = table.get(str(w[opt]))
                    if new:
                        w[opt] = new
                except (tk.TclError, KeyError):
                    pass
            for c in w.winfo_children():
                walk(c)
            if hasattr(w, "look"):
                w.look()
        walk(self.root)
        self.style()
        self.paint_tags()
        self.paint_view()
        dark_title(self.root)
        self.show_details()
        self.refresh()
        self.grid.later()

    # --- przeciąganie na okno
    def enable_drop(self):
        try:
            self.root.drop_target_register("DND_Files")
            self.root.dnd_bind("<<DropEnter>>", self.on_drag)
            self.root.dnd_bind("<<DropPosition>>", self.on_drag)
            self.root.dnd_bind("<<DropLeave>>", lambda e: (self.refresh(), e.action)[1])
            self.root.dnd_bind("<<Drop>>", self.on_drop)
        except (tk.TclError, AttributeError):
            self.dnd = False

    def on_drag(self, e):
        if self.dialog:
            return "refuse_drop"
        self.l_status.configure(text=tr("Upuść tutaj pliki albo foldery"))
        return "copy"

    def on_drop(self, e):
        if self.dialog:
            return "refuse_drop"
        paths = [p for p in self.root.tk.splitlist(e.data) if os.path.exists(p)]
        self.ui.put(("call", (lambda: self.add(paths)) if paths else self.refresh))
        return "copy"                               # nigdy "move": Eksplorator skasowałby oryginał

    # --- dodawanie i praca w tle
    def pick_files(self):
        self.add(filedialog.askopenfilenames(parent=self.root, title=tr("Wybierz pliki"), filetypes=[(tr("Muzyka"), "*.mp3 *.flac")]))

    def pick_folder(self):
        d = filedialog.askdirectory(parent=self.root, title=tr("Folder z muzyką (razem z podfolderami)"))
        if d:
            self.add([d])

    def save_upgrade(self):
        self.settings["upgrade"] = bool(self.upgrade.get())
        save_settings(self.settings)

    def start(self):
        """Rusza z okładkami dla wszystkiego, co czeka na liście."""
        if self.dialog:
            return
        ids = [iid for iid, it in self.items.items() if it.state == "new"]
        if not ids and not self.working() and (self.settings["upgrade"] or self.settings["replace"]):
            ids = [iid for iid, it in self.items.items() if it.state in ("has", "done")]    # włączona podmiana po fakcie
        if ids:
            on = [k for k in ("upgrade", "official", "titles", "safe", "rename", "fill", "replace") if self.settings.get(k)]
            self.log.write(f"=== START {APP_TITLE} {APP_VERSION}", tr("plików: {}", len(ids)), tr("włączone: ") + ", ".join(on))
        for iid in ids:
            self.enqueue(iid)
        self.settings["replace"] = False                 # wymuszenie działa na jeden Start
        self.refresh()

    def force_again(self):
        """Prawy klik: okładki zaznaczonych plików od nowa, nawet jeśli są dobre."""
        if not self.dialog:
            for iid in self.tree.selection():
                self.enqueue(iid, now=len(self.tree.selection()) <= 3, force=True)
            self.refresh()

    def add(self, paths, start=False):
        paths = list(paths)
        if not paths:
            return
        # po skończonej robocie nowe pliki zastępują starą listę; w trakcie pracy i przed Startem dopisują się.
        # 5 s: prawy klik na wielu plikach przysyła je po jednym
        fresh = not self.scanning and self.settled() and time.monotonic() - self.last_add > 5
        self.last_add = time.monotonic()
        self.scanning += 1
        self.refresh()

        def work():
            files = collect_mp3(paths, MUSIC)
            self.ui.put(("found", files, fresh, start, {p for p in files if self.skipped.has(p)}))
            for n in range(0, len(files), 50):
                part = [(p, quick_cover(p)) for p in files[n:n + 50]]
                self.ui.put(("call", lambda part=part, pct=min(100, (n + 50) * 100 // len(files)): self.probed(part, pct)))
        threading.Thread(target=work, daemon=True).start()

    def probed(self, part, pct):
        """Od razu po dodaniu wiadomo, które pliki nie mają okładki."""
        for path, cover in part:
            it = self.items.get(self.by_path.get(os.path.normcase(path)))
            if it and it.cover is None:
                it.cover = cover
        self.probe = pct if pct < 100 else None
        if self.only == "missing":
            self.apply_filter(True)
        self.refresh()

    def working(self):
        return any(i.state not in IDLE for i in self.items.values())

    def settled(self):
        """Lista załatwiona: wszystko skończone albo same duble już sprawdzone."""
        return not self.working() and (self.checked or not any(i.state == "new" for i in self.items.values()))

    def clear_all(self):
        """Wyczyść w każdej chwili: przerywa oczekujące i rozpoznawane, ale plik w trakcie zapisu daje dokończyć."""
        if self.dialog:
            return
        for it in self.items.values():
            with it.lock:
                if not it.saving:
                    it.gen += 1                      # wątki same porzucą nieaktualne zadania
        if any(it.saving for it in self.items.values()):
            self.root.after(150, self.clear_all)
            return
        self.clear_list()
        self.busy, self.nothing_found, self.last_add = False, False, -10.0
        self.refresh()

    def clear_list(self):
        self.tree.delete(*self.items)                # razem z ukrytymi przez filtr
        self.items, self.by_path, self.moved, self.checked = {}, {}, {}, False
        self.grid.clear()
        self.prev_token += 1
        self.l_img.configure(image="", text=tr("Podgląd okładki"))
        self.l_img.image = None
        self.l_name.configure(text="")
        self.l_how.configure(text="")

    def add_found(self, files, fresh=False, start=False, skip=()):
        self.scanning -= 1
        if fresh and files and self.items and self.settled() and self.dialog is None:
            self.clear_list()
        self.nothing_found = not any(os.path.normcase(p) not in self.by_path for p in files)
        self.checked = False
        for p in files:
            key = os.path.normcase(p)
            it = self.items.get(self.by_path.get(key))
            if it is None:
                it = Item(p)
                iid = self.tree.insert("", "end", text="  " + os.path.basename(p), values=it.values(), tags=("new",))
                self.items[iid], self.by_path[key] = it, iid
                if p in skip:
                    self.set_skip(iid)
                elif start:
                    self.enqueue(iid)
            elif start and it.state in ("error", "stopped", "new"):
                self.enqueue(self.by_path[key])
        if self.find_text or self.only != "all" or self.sort:
            self.apply_filter()
        else:
            self.stripes()

    # --- szukanie na liście
    def find_later(self):
        if self.find_job:
            self.root.after_cancel(self.find_job)
        self.find_job = self.root.after(150, self.find_now)

    def find_now(self):
        self.find_job = None
        text = " ".join(plain_text(self.e_find.get()).split())
        if text != self.find_text:
            self.find_text = text
            self.apply_filter()

    def clear_find(self):
        self.e_find.delete(0, "end")
        self.find_now()
        self.to_list()

    def to_list(self):
        """Z pola szukania na listę, na pierwszy wynik (albo na zaznaczony, jeśli dalej jest widoczny)."""
        if self.find_job:
            self.root.after_cancel(self.find_job)
            self.find_now()
        rows = self.tree.get_children()
        if rows:
            iid = self.selected() if self.selected() in rows else rows[0]
            (self.tree if self.view == "list" else self.grid).focus_set()
            self.tree.focus(iid)
            self.tree.selection_set(iid)
            self.see(iid)
        return "break"

    def found(self, it):
        name = plain_text(os.path.basename(it.path))
        return all(w in name for w in self.find_text.split())

    def jump(self, e):
        """Litery jak w Eksploratorze: „k” skacze do pliku na k, kolejne „k” do następnego, a szybko wpisane „kult” do „kult…”."""
        if not e.char or not e.char.isprintable() or e.state & 0x4 or (e.char == " " and not self.typed):
            return None
        rows, now = self.tree.get_children(), time.monotonic()
        self.typed = (self.typed if now - self.typed_at < 1 else "") + plain_text(e.char)
        self.typed_at = now
        if not rows:
            return "break"
        cur = rows.index(self.selected()) if self.selected() in rows else -1
        same = len(set(self.typed)) == 1                     # „kkk” to kolejne pliki na k
        want = self.typed[0] if same else self.typed
        start = cur + 1 if same else max(cur, 0)
        for n in range(len(rows)):
            iid = rows[(start + n) % len(rows)]
            if plain_text(os.path.basename(self.items[iid].path)).lstrip("„“\"'＂([ ").startswith(want):
                self.tree.selection_set(iid)
                self.tree.focus(iid)
                self.see(iid)
                break
        return "break"

    # --- sortowanie: klik w nagłówek, drugi klik odwraca, trzeci wraca do kolejności dodania
    def draw_heads(self):
        for col, text in (("#0", tr("Plik")), ("state", tr("Co się dzieje")), ("date", tr("Data")), ("pct", "%")):
            on = self.sort and self.sort[0] == col
            self.tree.heading(col, text=text + ((" ▼" if self.sort[1] else " ▲") if on else ""))

    def sort_by(self, col):
        first = col == "date"                            # daty najpierw od najnowszych
        if not self.sort or self.sort[0] != col:
            self.sort = (col, first)
        elif self.sort[1] == first:
            self.sort = (col, not first)
        else:
            self.sort = None
        self.draw_heads()
        self.apply_filter()
        if self.tree.selection():
            self.see(self.tree.selection()[0])

    def ordered(self):
        """Pliki w kolejności z listy."""
        if not self.sort:
            return list(self.items.items())
        col, back = self.sort
        states = ("work", "choose", "error", "stopped", "wait", "new", "done", "has", "skip")

        def name(it):
            return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", plain_text(os.path.basename(it.path)))]
        key = {"#0": name, "date": lambda it: it.mtime, "pct": lambda it: it.pct,
               "state": lambda it: (states.index(it.state) if it.state in states else 0, it.text)}[col]
        rows = sorted(self.items.items(), key=lambda x: name(x[1]))      # w obrębie tego samego stanu czy daty: po nazwie
        return sorted(rows, key=lambda x: key(x[1]), reverse=back)

    def apply_filter(self, keep=False):
        """keep: zaznaczone pliki zostają na liście, choć właśnie dostały okładkę i filtr by je schował."""
        stay = self.tree.selection() if keep else ()
        pos = 0
        for iid, it in self.ordered():
            if iid not in stay and (self.hidden(it) or self.find_text and not self.found(it)):
                self.tree.selection_remove(iid)          # przed ukryciem, bo potem ttk już tego nie zrobi
                self.tree.detach(iid)
            else:
                self.tree.move(iid, "", pos)
                pos += 1
        self.stripes()
        self.l_found.configure(text=tr("{} z {}", pos, len(self.items)) if self.find_text else "")
        if self.find_text and not self.b_unfind.winfo_manager():
            self.b_unfind.pack(side="right", padx=(6, 0), before=self.e_find)
        elif not self.find_text:
            self.b_unfind.pack_forget()
        self.refresh()

    def enqueue(self, iid, pick=None, now=False, force=False):
        """Dodaje do kolejki; trwające rozpoznawanie tego pliku zostaje przerwane. False = plik się właśnie zapisuje."""
        it = self.items[iid]
        with it.lock:
            if it.saving:
                return False
            it.gen += 1                              # od teraz stare zadanie jest nieważne
        it.manual = bool(pick) or now
        it.pick = pick or it.pick
        it.state, it.pct, it.text, it.how = "wait", 0, tr("Zaraz rusza") if it.manual else tr("Czeka"), ""
        self.engine.stop.clear()
        self.busy = True
        (self.fast if it.manual else self.jobs).put((
            iid, it.gen, it.path, {**self.settings, "replace": force or self.settings["replace"]}, it.pick, None, 0))
        self.draw(iid)
        return True

    def worker(self, jobs):
        while True:
            job = jobs.get()
            iid, gen, path, opts, pick, cands, tries = job[2] if jobs is self.slow else job
            it = self.items.get(iid)
            if it is None or it.gen != gen:
                continue

            def step(pct, text, it=it, gen=gen, iid=iid):
                if it.gen != gen:
                    raise Stopped
                if text:
                    self.ui.put(("step", iid, gen, pct, text))

            def commit(it=it, gen=gen):
                with it.lock:
                    if it.gen != gen:
                        raise Stopped
                    it.saving = True
            try:
                if tries:                            # wraca po limicie: poczekaj do końca przerwy
                    while ShazamPace.blocked() and not self.engine.stop.is_set():
                        step(30, tr("Limit Shazama, wznowię za {}", fmt_time(ShazamPace.blocked())))
                        self.engine.stop.wait(1)
                if self.engine.stop.is_set():
                    raise Stopped
                res = self.engine.process(path, step, opts, pick,
                                          lambda has: self.ui.put(("cover", iid, gen, has)), cands, commit)
                if res["state"] == "later" or (res.get("limited") and tries < 3):
                    it.saving = False                    # naprawa znaków w tagach mogła już coś zapisać
                    text = tr("Wrócę po przerwie Shazama") if res.get("limited") else tr("Czeka na rozpoznanie")
                    self.ui.put(("queued", iid, gen, 30, text, res))
                    self.slow.put((not it.manual, next(self.order), (
                        iid, gen, path, opts, pick, res["candidates"] if cands is None else cands,
                        tries + 1 if res.get("limited") else 0)))
                    continue
            except Stopped:
                res = {"state": "stopped"}
            except AppError as e:
                res = {"state": "error", "how": str(e)}
            except Exception as e:
                res = {"state": "error", "how": f"{type(e).__name__}: {e}"}
            self.log.result(path, res)
            self.ui.put(("result", iid, gen, res))

    def poll(self):
        if self.closing:
            return
        changed = refilter = False
        for _ in range(400):
            try:
                msg = self.ui.get_nowait()
            except queue.Empty:
                break
            changed = True
            kind = msg[0]
            if kind == "paths":
                self.add(msg[1], True)
                self.raise_window()
            elif kind == "found":
                self.add_found(*msg[1:])
            elif kind == "call":
                msg[1]()
            else:
                it = self.items.get(msg[1])
                if it is None or msg[2] != it.gen:
                    continue
                if kind == "cover":
                    refilter = refilter or it.cover != msg[3]
                    it.cover = msg[3]
                    continue
                if kind in ("step", "queued"):
                    it.state, it.pct, it.text = "work" if kind == "step" else "wait", msg[3], msg[4]
                    if kind == "queued":
                        it.candidates, it.duration = msg[5]["candidates"], msg[5].get("duration")
                else:
                    self.set_result(it, msg[3])
                    refilter = True
                    self.grid.drop(msg[1])
                    it.saving = False
                    if it.path != msg[3].get("path", it.path):
                        self.renamed(msg[1], msg[3]["path"])
                    if it.manual:                    # od razu widać, czy wybór się udał
                        it.manual = False
                        what = next((x for x in it.how.splitlines() if any(w in x for w in COVER_WORDS)), "")
                        self.toast = (f"{it.text}: {os.path.basename(it.path)}" + (f", {what}" if what else ""),
                                      time.monotonic() + 6)
                        self.root.after(6100, self.refresh)
                self.draw(msg[1])
                if it.state in FINISHED and self.tree.selection() == (msg[1],):
                    self.show_details()
                if it.state in FINISHED and isinstance(self.dialog, Chooser) and self.dialog.iid == msg[1]:
                    self.dialog.result_arrived()
        if refilter and self.only != "all":
            self.apply_filter(True)
        elif changed:
            self.refresh()
        self.root.after(60, self.poll)

    def visible(self, iid):
        return self.tree.exists(iid) and iid in self.tree.get_children()

    def renamed(self, iid, path):
        it = self.items[iid]
        self.by_path.pop(os.path.normcase(it.path), None)
        self.moved[os.path.normcase(it.path)] = path
        self.skipped.moved(it.path, path)
        self.covers.moved(it.path, path)
        it.path = path
        self.by_path[os.path.normcase(path)] = iid
        self.tree.item(iid, text="  " + os.path.basename(path))

    @staticmethod
    def set_result(it, res):
        it.state, it.how, it.limited = res["state"], res.get("how", ""), res.get("limited", False)
        it.pct = 100
        it.text = {"done": tr("Gotowe"), "has": tr("Ma już okładkę"), "choose": tr("Nie rozpoznane – wybierz"),
                   "error": tr("Błąd"), "stopped": tr("Zatrzymane")}[it.state]
        if res.get("complete"):
            it.text = tr("Już kompletny")
        elif res.get("kept"):
            it.text = tr("Nie znalazłem, okładka już była") + (tr(", nowa nazwa") if res.get("renamed") else "")
        if it.state == "choose":
            it.candidates, it.duration, it.song = res["candidates"], res["duration"], res["song"]
            if it.song:
                it.text = tr("To: ") + song_name(it.song)
            if not it.candidates:
                it.text = tr("Nie znalazłem – wklej link")

    def tags(self, iid):
        it = self.items[iid]
        return ("queued" if it.state == "wait" and it.pct else it.state,) + (("odd",) if self.tree.exists(iid) and self.tree.index(iid) % 2 else ())

    def stripes(self):
        """Co drugi wiersz ma lekkie tło, żeby wzrok nie skakał między wierszami."""
        for n, iid in enumerate(self.tree.get_children()):
            old = self.tree.item(iid, "tags")
            if ("odd" in old) != bool(n % 2):
                self.tree.item(iid, tags=self.tags(iid))

    def draw(self, iid):
        it = self.items[iid]
        self.tree.item(iid, values=it.values(), tags=self.tags(iid))
        self.grid.later()

    def refresh(self):
        if self.closing:
            return
        its = list(self.items.values())
        n = len(its)
        left = sum(i.state not in IDLE for i in its)
        new = sum(i.state == "new" for i in its)
        cnt = {s: sum(i.state == s for i in its) for s in FINISHED}
        pct = int(sum(i.pct for i in its) / (n - new)) if n > new else 0
        summary = []
        if cnt["done"]:
            summary.append(tr("wbudowane: {}", cnt['done']))
        for s, t in (("has", tr("bez zmian")), ("choose", tr("do wyboru")), ("error", tr("błędy")), ("stopped", tr("zatrzymane")), ("skip", tr("pominięte"))):
            if cnt[s]:
                summary.append(f"{t}: {cnt[s]}")
        if self.scanning:
            text = tr("Szukam plików z muzyką…")
        elif self.nothing_found and not left:
            text = tr("Nie było tam nowych plików MP3 ani FLAC")
        elif left:
            text = tr("Pracuję: {} z {}", n - new - left, n - new) + (tr(", na Start czeka: {}", new) if new else "") + (", " + ", ".join(summary) if summary else "")
        elif new:
            text = tr("Na liście: {}. Kliknij Start albo Sprawdź duble.", plural(new, 'plik', 'pliki', 'plików'))
        elif n:
            off = sum(i.state == "done" and any(w in i.how for w in OFFICIAL_WORDS) for i in its)
            text = tr("Koniec: ") + ", ".join(summary) + tr(", nowe oficjalne okładki: {}", off)
        else:
            text = (tr("Przeciągnij tu pliki albo foldery, albo użyj przycisków u góry. Nic nie ruszy, dopóki nie klikniesz Start.") if self.dnd
                    else tr("Dodaj pliki albo folder. Nic nie ruszy, dopóki nie klikniesz Start."))
        if self.probe is not None:
            text += tr(" Sprawdzam okładki: {}%", self.probe)
        self.l_status.configure(text=self.toast[0] if time.monotonic() < self.toast[1] else text)
        self.l_pct.configure(text=f"{pct}%" if n > new else "")
        self.bar["value"] = pct
        self.root.title(f"{pct}% – {APP_TITLE} {APP_VERSION}" if left else f"{APP_TITLE} {APP_VERSION}")
        self.b_choose.configure(text=tr("Wybierz ręcznie ({})", cnt['choose']) if cnt["choose"] else tr("Wybierz ręcznie"),
                                state="normal" if cnt["choose"] else "disabled")
        self.b_retry.configure(state="normal" if cnt["error"] + cnt["stopped"] or any(
            i.state == "choose" and i.limited for i in its) else "disabled")
        self.b_stop.configure(state="normal" if left else "disabled")
        self.b_clear.configure(state="normal" if n else "disabled")
        force = self.settings["replace"]
        again = not new and n and not left and (self.settings["upgrade"] or force)
        self.b_start.configure(state="normal" if new or again else "disabled",
                               text=(tr("▶  Wymuś od nowa") if force else tr("▶  Start: okładki")) + (f" ({new})" if new else ""))
        self.b_dup.configure(state="disabled" if self.scanning else "normal")
        missing = sum(i.cover is False and i.state != "skip" for i in its)
        self.c_filter.configure(text=tr("Pokaż tylko bez okładki ({})", missing) if n else tr("Pokaż tylko bez okładki"))
        self.grid.later()
        self.refresh_side()
        if menu_state() == "ok" or not WIN:
            self.b_menu.pack_forget()
        elif not self.b_menu.winfo_manager():
            self.b_menu.pack(side="right", padx=8)
        if self.busy and not left and not self.scanning:
            self.busy = False
            self.finished(n, cnt)

    def finished(self, n, cnt):
        self.log.write(tr("=== KONIEC"), self.l_status["text"])
        if n == 1:
            iid = next(iter(self.items))
            if self.visible(iid):
                self.tree.selection_set(iid)
            if cnt["choose"] and not self.dialog:
                self.root.after(100, lambda: self.open_chooser(iid))
        if self.settings["close_ok"] and cnt["done"] + cnt["has"] + cnt["skip"] == n and not self.dialog:
            self.l_status.configure(text=self.l_status["text"] + tr(", zaraz się zamknę"))
            self.root.after(2500, lambda: None if self.busy or self.scanning or self.dialog else self.close())

    def stop(self):
        self.engine.stop_all()

    def retry(self):
        if self.engine.stop.is_set() and any(i.state == "work" for i in self.items.values()):
            return
        for iid, it in self.items.items():
            if it.state in ("error", "stopped") or (it.state == "choose" and it.limited):
                self.enqueue(iid)
        self.refresh()

    # --- szczegóły zaznaczonego pliku
    def selected(self):
        s = self.tree.selection()
        return s[0] if s else None

    def set_language(self, code):
        """Zmienia język w otwartym oknie. Napisy z liczbami odświeżają się same w refresh()."""
        if code == LANG["code"]:
            return
        LANG["code"] = code
        table = EN if code == "en" else {v: k for k, v in reversed(EN.items())}

        def walk(w):
            if isinstance(w, ttk.Treeview):
                for col in ("#0", *w["columns"]):
                    old = w.heading(col, "text")
                    w.heading(col, text=table.get(old, old))
            elif isinstance(w, (tk.Label, tk.Button, tk.Checkbutton)):
                old = w["text"]
                if old in table:
                    w.configure(text=table[old])
            for c in w.winfo_children():
                walk(c)
        walk(self.root)
        self.draw_heads()
        for iid, it in self.items.items():
            it.text = table.get(it.text, it.text)
            it.how = "\n".join(table.get(x, x) for x in it.how.split("\n"))
            self.draw(iid)
        if menu_state() == "ok":                         # wpisy w Eksploratorze też po nowemu
            try:
                menu_install()
            except OSError:
                pass
        self.show_details()
        self.apply_filter()

    def refresh_side(self):
        it = self.items.get(self.selected())
        self.b_change.configure(state="normal" if it and not it.saving else "disabled")
        self.b_change.look()
        if it and it.state == "choose" and it.candidates:
            if not self.b_use.winfo_manager():
                self.b_use.pack(fill="x", padx=10, pady=(0, 6), before=self.b_change)
        else:
            self.b_use.pack_forget()
        self.b_folder.configure(state="normal" if it else "disabled")
        self.b_folder.look()

    def show_details(self):
        it = self.items.get(self.selected())
        self.refresh_side()
        if not it:
            return
        self.l_name.configure(text=os.path.basename(it.path))
        self.l_how.configure(text=self.proposal_text(it) if it.state == "choose" else it.how or it.text,
                             fg={"error": C_RED, "choose": C_TEXT}.get(it.state, C_MUTED))
        self.l_img.configure(image="", text=tr("Wczytuję…") if it.state in ("done", "has", "new", "skip") else tr("Brak okładki"))
        self.l_img.image = None
        self.prev_token += 1
        if it.state in ("done", "has", "new", "skip"):
            token = self.prev_token
            self.load_preview(self.l_img, self.px(268), lambda: token == self.prev_token, path=it.path)
        elif it.state == "choose" and it.candidates:
            token = self.prev_token
            self.l_img.configure(text=tr("Wczytuję propozycję…"))
            self.load_preview(self.l_img, self.px(268), lambda: token == self.prev_token, vid=it.candidates[0]["id"])

    @staticmethod
    def proposal_text(it):
        if it.song:
            text = tr("Rozpoznane ({}):\n{}\n\n", it.song['src'], song_name(it.song))
        else:
            text = (it.how or tr("Nie rozpoznane")) + "\n\n"
        if not it.candidates:
            return text + tr("Nie znalazłem filmu. Kliknij „Inna okładka…” i wklej link.")
        c = it.candidates[0]
        return (text + f"{tr('Propozycja') if it.song else tr('Najbliższy wynik z YouTube')}:\n{c['title']}\n"
                f"{c['channel']} · {fmt_time(c['duration'])} ({match_hint(c, it.duration)})")

    def accept_proposal(self, _event=None):
        """Bierze pierwszą propozycję. Zaznaczenie zostaje na tym pliku, żeby było widać, co wyszło."""
        iid = self.selected()
        it = self.items.get(iid)
        if not it or it.state != "choose" or not it.candidates or self.dialog:
            return
        c = it.candidates[0]
        self.enqueue(iid, {"url": "https://www.youtube.com/watch?v=" + c["id"], "title": c["title"],
                           "channel": c["channel"], "song": it.song})
        self.show_details()
        self.refresh()

    def load_preview(self, lab, width, valid, **src):
        def show(png):
            if not valid() or not lab.winfo_exists():
                return
            try:
                img = tk.PhotoImage(file=png) if png else None
            except tk.TclError:
                img = None
            lab.configure(image=img or "", text="" if img else tr("Brak okładki") if src.get("path") else tr("Nie da się pokazać"))
            lab.image = img
            if png:
                try:
                    os.remove(png)
                except OSError:
                    pass

        def work():
            try:
                png = Engine(self.settings).preview(self.tmp, width, **src)
            except Exception:
                png = None
            self.ui.put(("call", lambda: show(png)))
        threading.Thread(target=work, daemon=True).start()

    def show_in_folder(self):
        it = self.items.get(self.selected())
        if it and WIN:
            subprocess.Popen(f'explorer /select,"{it.path}"')

    def play(self):
        """Puszcza zaznaczony plik w domyślnym odtwarzaczu Windowsa."""
        it = self.items.get(self.selected())
        if not it:
            return
        try:
            os.startfile(it.path)
        except (OSError, AttributeError) as e:
            self.toast = (tr("Nie da się otworzyć: {}", e), time.monotonic() + 6)
            self.refresh()
            self.root.after(6100, self.refresh)

    # --- menu pod prawym klikiem na liście
    def show_menu(self, e):
        iid = self.row_at(e)
        if not iid or self.dialog:
            return
        if iid not in self.tree.selection():             # prawy klik na zaznaczonej grupie zostawia grupę
            self.tree.selection_set(iid)
        self.tree.focus(iid)
        ids = self.tree.selection()
        its = [self.items[i] for i in ids]
        one, n = len(ids) == 1, f" ({len(ids)})" if len(ids) > 1 else ""
        old = sum(bool(self.history.get(it.path)) for it in its)
        skipped = all(it.state == "skip" for it in its)
        groups = (
            ((one, "\ue768", C_GREEN, tr("Odtwórz"), "Ctrl+P", self.play),),
            ((one and not its[0].saving, "\ue8b9", C_ACCENT, tr("Inna okładka…"), "", self.choose_selected),
             (True, "\ue8e5", C_ACCENT, tr("Własna okładka: plik lub link…") + n, "", self.own_cover),
             (True, "\ue896", C_ACCENT, tr("Ściągnij okładkę od nowa") + n, "", self.force_again),
             (True, "\ue81c", C_ACCENT, tr("Przywróć oryginalną okładkę") + n, "", self.old_cover),
             (any(it.cover is not False for it in its), "\ue74d", C_RED, tr("Usuń okładkę") + n, "", self.remove_cover)),
            ((one and not its[0].saving, "\ue8ac", C_YELLOW, tr("Zmień nazwę…"), "F2", self.open_rename),
             (one, "\ue8c8", C_YELLOW, tr("Kopiuj tytuł"), "Ctrl+C", self.copy_title),
             (True, "\ue8ec", C_YELLOW, tr("Pokaż tagi") + n, "Ctrl+T", self.open_tags),
             (old, "\ue7a7", C_YELLOW, tr("Przywróć starą nazwę i tagi") + (f" ({old})" if n else ""), "", self.undo)),
            ((one, "\ue721", C_MUTED, tr("Szukaj w YouTube"), "", self.search_youtube),
             (one, "\ue838", C_MUTED, tr("Pokaż w folderze"), "", self.show_in_folder),
             (True, "\ue893", C_MUTED, (tr("Cofnij pominięcie") if skipped else tr("Pomiń, nic więcej się nie da")) + n, "", self.toggle_skip)))
        entries = []
        for g in groups:
            entries += ([None] if entries else []) + [x[1:] for x in g if x[0]]
        self.menu = Popup(self, e.x_root, e.y_root, entries)

    def set_skip(self, iid):
        it = self.items[iid]
        it.state, it.pct, it.text, it.how = "skip", 100, tr("Pominięty – zrobione, co się dało"), ""
        self.draw(iid)

    def toggle_skip(self):
        """Oznacza zaznaczone pliki jako załatwione: Start ich nie rusza, także po ponownym uruchomieniu programu."""
        ids = [i for i in self.tree.selection() if i in self.items]
        if not ids or self.dialog:
            return
        on = any(self.items[i].state != "skip" for i in ids)
        ids = [i for i in ids if self.claim(self.items[i].path)]      # bez tych, które się właśnie zapisują
        try:
            done = {self.items[i].path for i in ids}
            self.skipped.change(done, on)
        except OSError as e:
            messagebox.showerror(APP_TITLE, tr("Nie udało się zapisać listy pominiętych:\n{}", e.strerror or e), parent=self.root)
            done = set()
        for i in ids:
            it = self.items[i]
            if it.path not in done:
                self.requeue(it.path)
            elif on:
                self.set_skip(i)
            else:
                it.state, it.pct, it.text, it.how = "new", 0, tr("Czeka na Start"), ""
                self.draw(i)
        files = plural(len(done), "plik", "pliki", "plików")
        self.toast = (tr("Pominięte: {}. Start ich nie ruszy.", files) if on else tr("Znowu do zrobienia: {}", files), time.monotonic() + 4)
        if self.only != "all":
            self.apply_filter(True)
        self.show_details()
        self.refresh()
        self.root.after(4100, self.refresh)

    def undo(self):
        """Przywraca nazwy i tagi sprzed zmian i oznacza pliki jako pominięte, żeby Start nie zmienił ich znowu."""
        self.by_hand([i for i in self.tree.selection() if self.history.get(self.items[i].path)], tr("Przywracam starą nazwę i tagi"),
                     lambda path: Engine(self.settings, self.history).restore(path), tr("Przywrócony, Start go nie ruszy"))

    def remove_cover(self):
        """Usuwa złą okładkę. Plik jest potem pomijany, bo Start wstawiłby tę samą."""
        ids = self.tree.selection()
        if self.dialog or len(ids) > 1 and not messagebox.askyesno(
                APP_TITLE, tr("Usunąć okładki z {}?", plural(len(ids), 'pliku', 'plików', 'plików')), parent=self.root):
            return

        def drop(path):
            Engine(self.settings).drop_cover(path)
            return path
        self.by_hand(ids, tr("Usuwam okładkę"), drop, tr("Okładka usunięta – dwuklik, żeby wybrać inną"), False)

    def old_cover(self):
        """Okładka, z którą plik był na początku. Traktowana jak wybrana ręcznie, więc Start jej nie ruszy."""
        self.by_hand(self.tree.selection(), tr("Przywracam oryginalną okładkę"), lambda path: Engine(self.settings).original_cover(path),
                     tr("Oryginalna okładka, Start jej nie ruszy"), True, skip=False)

    def own_cover(self):
        ids = [i for i in self.tree.selection() if not self.items[i].saving]
        if ids and self.dialog is None:
            self.dialog = OwnCover(self, ids)

    def by_hand(self, ids, doing, fn, text, cover=None, skip=True, end=None):
        """Wykonuje fn(ścieżka) -> nowa ścieżka na podanych plikach. skip: potem są pomijane przez Start."""
        if self.dialog:
            return
        was = {i: self.items[i].state for i in ids if i in self.items}
        ids = [i for i in ids if i in self.items and self.claim(self.items[i].path)]
        if not ids:
            return
        for i in ids:
            it = self.items[i]
            it.state, it.pct, it.text = "work", 50, doing
            self.draw(i)
        jobs = [(i, self.items[i].path) for i in ids]

        def work():
            for i, path in jobs:
                try:
                    new, err = fn(path), ""
                except (AppError, OSError) as e:
                    new, err = path, str(e)
                self.log.write(tr("BŁĄD") if err else tr("RĘCZNIE"), path, doing, err or (tr("nazwa: ") + os.path.basename(new) if new != path else ""))
                self.ui.put(("call", lambda i=i, new=new, err=err: done(i, new, err)))
            if end:
                end()

        def done(i, new, err):
            it = self.items.get(i)
            if not it:
                return
            if new != it.path:
                self.renamed(i, new)
            if err:
                it.state, it.pct, it.text, it.how = "error", 100, tr("Błąd"), err
            elif not skip:
                if was[i] == "skip":
                    self.set_skip(i)
                elif was[i] in ("new", "wait", "work"):        # tagi i nazwa czekają jeszcze na Start
                    it.state, it.pct, it.how = "new", 0, ""
                else:
                    it.state, it.pct, it.how = "done", 100, ""
                it.text, it.cover = text + (tr(", czeka na Start") if it.state == "new" else ""), cover
            else:
                try:
                    self.skipped.change([new], True)
                except OSError:
                    pass
                self.set_skip(i)
                it.text = text
                if cover is not None:
                    it.cover = cover
            self.grid.drop(i)
            self.draw(i)
            self.show_details()
        threading.Thread(target=work, daemon=True).start()
        self.refresh()

    def unskip_all(self):
        """Wszystkie pominięte znowu do zrobienia, np. po latach, gdy coś się już mogło pojawić."""
        self.skipped.clear()
        for iid, it in self.items.items():
            if it.state == "skip":
                it.state, it.pct, it.text = "new", 0, tr("Czeka na Start")
                self.draw(iid)

    def nice_title(self, it):
        """Ładna nazwa zaznaczonego pliku, bez zmieniania czegokolwiek."""
        try:
            tags = Engine(self.settings).read_mp3(it.path)["tags"]
        except (AppError, OSError):
            tags = {}
        return suggest_name(base_name(it.path), fix_signs(tags, base_name(it.path)))

    def copy_title(self):
        it = self.items.get(self.selected())
        if it:
            text = self.nice_title(it)
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self.toast = (tr("Skopiowane: ") + text, time.monotonic() + 4)
            self.refresh()
            self.root.after(4100, self.refresh)

    def search_youtube(self):
        it = self.items.get(self.selected())
        if it:
            webbrowser.open("https://www.youtube.com/results?" + urllib.parse.urlencode({"search_query": self.nice_title(it)}))

    def open_rename(self):
        iid = self.selected()
        if iid and self.dialog is None and not self.items[iid].saving:
            self.dialog = Rename(self, iid)

    def open_tags(self):
        ids = [i for i in self.tree.get_children() if i in self.tree.selection()]
        if ids and self.dialog is None:
            self.dialog = Tags(self, [self.items[i].path for i in ids])

    # --- ręczny wybór
    def choose_next(self):
        iid = next((i for i, it in self.ordered() if it.state == "choose"), None)
        if iid:
            if self.visible(iid):
                self.tree.selection_set(iid)
                self.see(iid)
            self.open_chooser(iid)

    def choose_selected(self):
        iid = self.selected()
        if iid and not self.items[iid].saving:
            self.open_chooser(iid)

    def open_chooser(self, iid):
        if self.dialog is None:
            self.dialog = Chooser(self, iid)

    # --- prawy klik i ustawienia
    def install_menu(self):
        try:
            menu_install()
        except OSError as e:
            messagebox.showerror(APP_TITLE, tr("Nie udało się dodać wpisu:\n{}", e), parent=self.root)
        self.refresh()

    def open_settings(self):
        if self.dialog is None:
            self.dialog = Settings(self)

    def open_duplicates(self):
        """Szuka wśród wszystkich plików z listy, także tych, które czekają, a gdy lista jest pusta, w wybranym folderze."""
        if self.dialog is not None:
            return
        paths = [i.path for i in self.items.values()]
        if not paths:
            d = filedialog.askdirectory(parent=self.root, title=tr("Gdzie szukać dubli (razem z podfolderami)"))
            if not d:
                return
            paths = [d]
        self.dialog = Duplicates(self, paths)
        self.checked = True

    def current(self, path):
        """Ścieżka po ewentualnej zmianie nazwy w międzyczasie."""
        for _ in range(5):
            new = self.moved.get(os.path.normcase(path))
            if not new or os.path.normcase(new) == os.path.normcase(path):
                break
            path = new
        return path

    def claim(self, path):
        """Zabiera plik z kolejki, żeby można go było usunąć albo przemianować. False = właśnie się zapisuje."""
        it = self.items.get(self.by_path.get(os.path.normcase(path)))
        if it is None:
            return True
        with it.lock:
            if it.saving:
                return False
            it.gen += 1
        return True

    def requeue(self, path):
        """Po zabraniu: jeśli plik dalej istnieje i czekał w kolejce, wraca do niej."""
        iid = self.by_path.get(os.path.normcase(path))
        if iid and self.items[iid].state not in IDLE:
            self.enqueue(iid, now=self.items[iid].manual)

    def forget(self, path):
        iid = self.by_path.pop(os.path.normcase(path), None)
        if iid:
            del self.items[iid]
            self.tree.delete(iid)

    def raise_window(self):
        if self.root.state() == "iconic":
            self.root.deiconify()
        self.root.lift()

    def close(self):
        if self.closing:
            return
        if self.working() and not messagebox.askyesno(
                APP_TITLE, tr("Program jeszcze pracuje. Zamknąć?\n\nPliki, których nie skończył, zostaną bez zmian."),
                parent=self.root):
            return
        self.closing = True
        if self.sock:
            self.sock.close()
        self.engine.stop_all()           # nic nowego się już nie zacznie
        self.root.withdraw()
        end = time.time() + 6            # chwila na posprzątanie plików tymczasowych
        working = {iid for iid, i in self.items.items() if i.state == "work"}
        while working and time.time() < end:
            try:
                m = self.ui.get(timeout=0.2)
            except queue.Empty:
                continue
            if m[0] == "result":
                working.discard(m[1])
        shutil.rmtree(self.tmp, ignore_errors=True)
        self.root.destroy()


class Dialog(tk.Toplevel):
    def __init__(self, app, title, w, h):
        super().__init__(app.root, bg=C_BG)
        self.app = app
        self.title(title)
        self.transient(app.root)
        r = app.root
        x = r.winfo_rootx() + (r.winfo_width() - app.px(w)) // 2
        y = r.winfo_rooty() + (r.winfo_height() - app.px(h)) // 2
        self.geometry(f"{app.px(w)}x{min(app.px(h), self.winfo_screenheight() - 80)}+{max(0, x)}+{max(0, y)}")
        self.bind("<Escape>", lambda _e: self.close())
        self.protocol("WM_DELETE_WINDOW", self.close)
        dark_title(self)
        self.wait_visibility()
        self.grab_set()
        self.focus_set()

    def close(self):
        self.app.dialog = None
        self.destroy()
        self.app.refresh()

    def entry(self, parent, value=""):
        e = tk.Entry(parent, bg=C_INPUT, fg=C_TEXT, insertbackground=C_TEXT, relief="flat", font=(FONT, 10),
                     highlightthickness=1, highlightbackground=C_LINE, highlightcolor=C_ACCENT)
        e.insert(0, value)
        return e


class Chooser(Dialog):
    """Ręczny wybór filmu, z którego ma być okładka."""

    def __init__(self, app, iid):
        self.iid, self.it = iid, app.items[iid]
        self.cands, self.token, self.searching, self.song = [], 0, False, self.it.song
        self.touched = False                         # po własnym szukaniu lub wyborze nie podmieniamy listy
        super().__init__(app, tr("Wybierz okładkę"), 980, 540)
        stem = os.path.splitext(os.path.basename(self.it.path))[0]
        self.stem = stem
        self.l_head = label(self, stem, size=11, bold=True, wraplength=app.px(830))
        self.l_head.pack(fill="x", padx=14, pady=(12, 0))
        self.l_dur = label(self, "", C_MUTED, 9)
        self.l_dur.pack(fill="x", padx=14)
        self.l_song = label(self, "", C_ACCENT, 11, bold=True, wraplength=app.px(860))
        self.l_song.pack(fill="x", padx=14, pady=(2, 6))

        row = tk.Frame(self, bg=C_BG)
        row.pack(fill="x", padx=14)
        self.e_q = self.entry(row, song_name(self.song) if self.song else Engine.query(stem, {}))
        self.e_q.pack(side="left", fill="x", expand=True, ipady=5)
        self.b_search = button(row, tr("Szukaj"), self.search)
        self.b_search.pack(side="left", padx=(8, 0))
        self.b_shazam = button(row, tr("Rozpoznaj utwór"), self.recognize)
        self.b_shazam.pack(side="left", padx=(8, 0))
        self.e_q.bind("<Return>", lambda _e: self.search())

        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=14, pady=12)
        self.b_ok = button(foot, tr("Użyj tej okładki"), self.accept, primary=True)
        self.b_ok.pack(side="right")
        button(foot, tr("Pomiń"), self.close).pack(side="right", padx=8)
        button(foot, tr("Otwórz film"), self.open_video).pack(side="left")
        link = tk.Frame(self, bg=C_BG)
        link.pack(side="bottom", fill="x", padx=14)
        label(link, tr("albo wklej link:"), C_MUTED).pack(side="left", padx=(0, 8))
        self.exact = tk.BooleanVar(self, value=self.it.state in ("done", "has"))   # zmiana gotowej = nie chcę tej oficjalnej
        check(link, tr("Okładka dokładnie z tego filmu"), self.exact).pack(side="right", padx=(10, 0))
        self.e_url = self.entry(link)
        self.e_url.pack(side="left", fill="x", expand=True, ipady=5)
        self.e_url.bind("<KeyRelease>", lambda _e: self.url_changed())
        self.e_url.bind("<<Paste>>", lambda _e: self.after(10, self.url_changed))
        self.e_url.bind("<Return>", lambda _e: self.accept())

        body = tk.Frame(self, bg=C_BG)
        body.pack(fill="both", expand=True, padx=14, pady=10)
        holder = tk.Frame(body, bg=C_INPUT, width=app.px(270), height=app.px(152))
        holder.pack(side="right", anchor="n", padx=(10, 0))
        holder.pack_propagate(False)
        self.l_img = tk.Label(holder, bg=C_INPUT, fg=C_MUTED, font=(FONT, 9))
        self.l_img.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(body, style="Small.Treeview", columns=("ch", "dur", "hint"), selectmode="browse")
        self.tree.tag_configure("good", foreground=C_GREEN)
        for col, text, w, s in (("#0", tr("Film"), 230, True), ("ch", tr("Kanał"), 115, False), ("dur", tr("Długość"), 60, False),
                                ("hint", tr("Zgodność z plikiem"), 215, False)):
            self.tree.heading(col, text=text, anchor="w")
            self.tree.column(col, width=app.px(w), stretch=s, anchor="w")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", lambda _e: self.selected())
        self.tree.bind("<Double-1>", lambda e: self.tree.identify_row(e.y) and self.accept())
        self.tree.bind("<Button-1>", lambda _e: setattr(self, "touched", True), add="+")

        self.show_length(self.it.duration)
        if self.it.candidates:
            self.fill(self.it.candidates)
        else:
            self.search()

    def show_length(self, dur):
        self.dur = dur
        self.info(tr("Długość pliku: {}", fmt_time(dur)) if dur else "")
        if self.song:
            self.l_song.configure(text=tr("Rozpoznane ({}): {}", self.song['src'], song_name(self.song)), fg=C_ACCENT)
        else:
            why = (self.it.how.replace("\n", ", ") if self.it.state == "choose" else
                   "" if self.it.state in IDLE else tr("Jeszcze nie rozpoznane. Gdy sam wybierzesz, przerwę rozpoznawanie."))
            self.l_song.configure(text=why or tr("Utwór nierozpoznany"), fg=C_MUTED)

    def result_arrived(self):
        """Rozpoznawanie skończyło się przy otwartym oknie."""
        if self.it.state == "choose" and self.it.song and not self.song and not self.searching and not self.touched:
            self.song = self.it.song
            self.e_q.delete(0, "end")
            self.e_q.insert(0, song_name(self.song))
            self.show_length(self.it.duration)
            self.fill(self.it.candidates or [])
        elif self.it.state == "done":
            self.l_song.configure(text=tr("Program właśnie sam znalazł okładkę. Możesz ją zostawić (Pomiń) albo zmienić."),
                                  fg=C_GREEN)
        elif not self.song:
            self.show_length(self.it.duration)

    def info(self, text, color=None):
        self.l_dur.configure(text=text, fg=color or C_MUTED)

    def fill(self, cands):
        self.cands = cands
        self.tree.delete(*self.tree.get_children())
        for i, c in enumerate(cands):
            self.tree.insert("", "end", iid=str(i), text="  " + c["title"],
                             values=(c["channel"], fmt_time(c["duration"]), match_hint(c, self.dur)),
                             tags=("good",) if c.get("matches") else ())
        if cands:
            self.tree.selection_set("0")
        else:
            self.l_img.configure(image="", text=tr("Nic nie znalazłem"))

    def busy(self, on):
        self.searching = on
        for b in (self.b_search, self.b_shazam):
            b.configure(state="disabled" if on else "normal")

    def search(self):
        q = self.e_q.get().strip()
        if not self.searching and q:
            self.touched = self.touched or bool(self.cands)
            self.info(tr("Szukam w YouTube… (kilka sekund)"), C_ACCENT)
            self.background(q)

    def recognize(self):
        if not self.searching:
            self.info(tr("Rozpoznaję utwór…"), C_ACCENT)
            self.background(None)

    def background(self, q):
        """q=None: najpierw rozpoznanie (AcoustID, Shazam), potem szukanie tego, co rozpoznał."""
        self.busy(True)
        path, stem, eng, ui, song = self.it.path, self.stem, Engine(self.app.settings), self.app.ui, self.song

        def step(pct, text):
            ui.put(("call", lambda: self.winfo_exists() and self.info(f"{text}…  {pct}%", C_ACCENT)))

        def work():
            res, err, new = None, None, song
            try:
                info = eng.read_mp3(path)
                if q is None:
                    new, note, _limited = eng.recognize(path, info["duration"], step)
                    if not new:
                        raise AppError(note.replace("\n", ", "))
                    step(60, tr("Szukam: ") + song_name(new))
                    cands = rank_for_song(eng.search(song_name(new)), new, info["duration"])
                elif song:
                    cands = rank_for_song(eng.search(q), song, info["duration"])
                else:
                    cands = rank_candidates(eng.search(q), stem, info)
                res = cands, info["duration"]
            except AppError as e:
                err = str(e)
            except Exception as e:
                err = f"{type(e).__name__}: {e}"
            ui.put(("call", lambda: self.found(res, err, new)))
        threading.Thread(target=work, daemon=True).start()

    def found(self, res, err, song):
        if not self.winfo_exists():
            return
        self.busy(False)
        if song and song != self.song:
            self.song = song
            self.e_q.delete(0, "end")
            self.e_q.insert(0, song_name(song))
        if err:
            self.info(err, C_RED)
            return
        self.show_length(res[1])
        self.fill(res[0])

    def current_url(self):
        url = self.e_url.get().strip()
        if url:
            if youtube_id(url):
                return "https://www.youtube.com/watch?v=" + youtube_id(url)
            return url if re.fullmatch(r"https?://\S+", url) else None
        sel = self.tree.selection()
        return "https://www.youtube.com/watch?v=" + self.cands[int(sel[0])]["id"] if sel else None

    def selected(self):
        if self.tree.selection():
            self.e_url.delete(0, "end")
            self.preview()

    def url_changed(self):
        self.touched = True
        if self.e_url.get().strip() and self.tree.selection():
            self.tree.selection_set(())
        self.preview()

    def preview(self):
        vid = youtube_id(self.current_url() or "")
        self.token += 1
        token = self.token
        self.l_img.configure(image="", text=tr("Wczytuję…") if vid else "")
        self.l_img.image = None
        if vid:
            self.app.load_preview(self.l_img, self.app.px(270), lambda: token == self.token, vid=vid)

    def open_video(self):
        url = self.current_url()
        if url:
            webbrowser.open(url)

    def accept(self):
        url = self.current_url()
        if not url:
            self.info(tr("Zaznacz film na liście albo wklej link"), C_RED)
            return
        pick = {"url": url, "song": self.song, "exact": bool(self.exact.get()) or not self.app.settings["official"]}
        sel = self.tree.selection()
        if sel and not self.e_url.get().strip():
            c = self.cands[int(sel[0])]
            pick.update(title=c["title"], channel=c["channel"])
        if not self.app.enqueue(self.iid, pick):
            self.info(tr("Program właśnie zapisuje ten plik, spróbuj za sekundę"), C_YELLOW)
            return
        self.close()


class Rename(Dialog):
    """Zmiana nazwy pliku z gotową propozycją."""

    def __init__(self, app, iid):
        self.iid, self.it = iid, app.items[iid]
        super().__init__(app, tr("Zmień nazwę"), 720, 230)
        self.old, self.ext = os.path.splitext(os.path.basename(self.it.path))
        label(self, tr("Teraz: ") + self.old, C_MUTED, 9, wraplength=app.px(690)).pack(fill="x", padx=14, pady=(14, 6))
        self.e = self.entry(self, app.nice_title(self.it))
        self.e.pack(fill="x", padx=14, ipady=6)
        self.l_info = label(self, "", C_MUTED, 9, wraplength=app.px(690))
        self.l_info.pack(fill="x", padx=14, pady=(6, 0))
        self.tags = tk.BooleanVar(self, value=app.settings["titles"] and not is_flac(self.it.path))
        c = check(self, tr("Popraw też tagi: przed „ - ” wykonawca, po nim tytuł"), self.tags)
        c.pack(anchor="w", padx=10, pady=(4, 0))
        if is_flac(self.it.path):
            c.configure(state="disabled")
        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=14, pady=12)
        self.b_ok = button(foot, tr("Zmień nazwę"), self.save, primary=True)
        self.b_ok.pack(side="right")
        self.b_again = button(foot, tr("Zmień i szukaj ponownie"), lambda: self.save(True))
        self.b_again.pack(side="right", padx=8)
        button(foot, tr("Anuluj"), self.close).pack(side="right")
        button(foot, tr("Przywróć obecną"), self.reset).pack(side="left")
        self.e.bind("<Return>", lambda _e: self.save())
        self.e.bind("<KeyRelease>", lambda _e: self.check())
        self.e.focus_set()
        self.e.select_range(0, "end")
        self.e.icursor("end")
        self.check()

    def reset(self):
        self.e.delete(0, "end")
        self.e.insert(0, self.old)
        self.check()

    def target(self):
        return os.path.join(os.path.dirname(self.it.path), file_name(self.e.get()) + self.ext)

    def check(self):
        """Podpowiada, co się stanie; True = można zapisać."""
        name, dst = file_name(self.e.get()), self.target()
        same_file = os.path.normcase(dst) == os.path.normcase(self.it.path)
        if not name:
            text, col, ok = tr("Wpisz nazwę"), C_YELLOW, False
        elif os.path.exists(dst) and not same_file:
            text, col, ok = tr("Taki plik już jest w tym folderze, zmień coś w nazwie"), C_YELLOW, False
        elif name == self.old:
            text, col, ok = tr("To jest obecna nazwa"), C_MUTED, True
        elif name != self.e.get().strip():
            text, col, ok = tr("Windows nie pozwala na niektóre znaki, więc będzie: {}", name), C_MUTED, True
        else:
            text, col, ok = tr("Popraw, jeśli chcesz, i wciśnij Enter"), C_MUTED, True
        self.l_info.configure(text=text, fg=col)
        return ok

    def save(self, again=False):
        if not self.check():
            return
        app, old, dst = self.app, self.it.path, self.target()
        if not app.claim(old):
            self.l_info.configure(text=tr("Program właśnie zapisuje ten plik, spróbuj za sekundę"), fg=C_YELLOW)
            return
        try:
            before = Engine(app.settings).read_mp3(old)["tags"]
        except (AppError, OSError):
            before = None
        try:
            if dst != old:
                os.rename(old, dst)
                app.renamed(self.iid, dst)
            if before is not None and (dst != old or self.tags.get()):
                app.history.add(old, dst, before)
        except OSError as e:
            app.requeue(old)
            self.l_info.configure(text=tr("Nie da się zmienić nazwy: {}", e.strerror or e), fg=C_RED)
            return
        if self.tags.get():
            self.l_info.configure(text=tr("Zapisuję tagi…"), fg=C_ACCENT)
            self.update_idletasks()
            try:
                eng = Engine(app.settings)
                old_tags, name = eng.read_mp3(dst)["tags"], " ".join(self.e.get().split())
                pair = re.match(r"(.+?)\s+[-–—]\s+(.+)", name)
                eng.write_tags(dst, old_tags, {"artist": pair[1], "title": strip_junk(pair[2])} if pair
                               else {"title": strip_junk(name)})
            except (AppError, OSError) as e:
                messagebox.showwarning(APP_TITLE, tr("Nazwa zmieniona, ale tagi zostały stare:\n{}", e), parent=self)
        if again:
            app.enqueue(self.iid, now=True)
        else:
            app.requeue(dst)                         # jeśli czekał w kolejce, czeka dalej, już pod nową nazwą
        self.close()
        app.show_details()


class OwnCover(Dialog):
    """Okładka z dysku albo z linku do obrazka, z podglądem przed wstawieniem."""

    def __init__(self, app, ids):
        self.ids, self.img, self.token, self.closed, self.job, self.kept = ids, None, 0, False, None, False
        self.tmp = tempfile.mkdtemp(prefix="coverme_")
        super().__init__(app, tr("Własna okładka"), 640, 520)
        name = os.path.basename(app.items[ids[0]].path) if len(ids) == 1 else \
            tr("Ta sama okładka dla {}", plural(len(ids), 'pliku', 'plików', 'plików'))
        label(self, name, size=11, bold=True, wraplength=app.px(600)).pack(fill="x", padx=14, pady=(12, 8))
        label(self, tr("Wklej link do obrazka albo wybierz plik z dysku:"), C_MUTED, 9).pack(fill="x", padx=14)
        row = tk.Frame(self, bg=C_BG)
        row.pack(fill="x", padx=14, pady=(4, 0))
        button(row, tr("Z dysku…"), self.browse).pack(side="right", padx=(8, 0))
        self.e = self.entry(row)
        self.e.pack(side="left", fill="x", expand=True, ipady=6)
        self.l_info = label(self, "", C_MUTED, 9, wraplength=app.px(600))
        self.l_info.pack(fill="x", padx=14, pady=(6, 0))
        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=14, pady=12)
        self.b_ok = button(foot, tr("Wstaw okładkę"), self.save, primary=True)
        self.b_ok.configure(state="disabled")
        self.b_ok.pack(side="right")
        button(foot, tr("Anuluj"), self.close).pack(side="right", padx=8)
        box = tk.Frame(self, bg=C_CARD)
        box.pack(fill="both", expand=True, padx=14, pady=(8, 0))
        box.pack_propagate(False)
        self.l_img = tk.Label(box, bg=C_CARD, fg=C_MUTED, text=tr("Tu będzie podgląd"), font=(FONT, 9))
        self.l_img.pack(expand=True)
        self.e.bind("<KeyRelease>", lambda _e: self.later())
        self.e.bind("<<Paste>>", lambda _e: self.later())
        self.e.bind("<Return>", lambda _e: self.save() if self.img else self.load())
        self.text = ""
        self.e.focus_set()
        try:                                             # link już skopiowany: wkleja się sam
            clip = self.clipboard_get().strip()
        except tk.TclError:
            clip = ""
        if re.match(r"https?://\S+$|data:image/", clip, re.I):
            self.e.insert(0, clip)
            self.e.select_range(0, "end")
            self.later()

    def close(self):
        self.closed = True
        if not self.kept:
            shutil.rmtree(self.tmp, ignore_errors=True)
        super().close()

    def browse(self):
        p = filedialog.askopenfilename(parent=self, title=tr("Wybierz obrazek"), filetypes=[
            (tr("Obrazki"), "*.jpg *.jpeg *.png *.webp *.bmp *.gif *.jfif *.avif"), (tr("Wszystkie"), "*.*")])
        if p:
            self.e.delete(0, "end")
            self.e.insert(0, os.path.normpath(p))
            self.load()

    def later(self):
        if self.job:
            self.after_cancel(self.job)
        self.job = self.after(500, self.load)

    def load(self):
        src = self.e.get().strip()
        if src == self.text:
            return
        self.text, self.img = src, None
        self.token += 1
        self.b_ok.configure(state="disabled")
        self.l_img.configure(image="", text=tr("Tu będzie podgląd"))
        if not src:
            self.l_info.configure(text="")
            return
        self.l_info.configure(text=tr("Pobieram obrazek…") if "://" in src[:8] else tr("Wczytuję obrazek…"), fg=C_ACCENT)
        token, size = self.token, self.app.px(270)

        def work():
            engine, img, png, err = Engine(self.app.settings), None, None, ""
            try:
                img = engine.own_image(src, self.tmp)
                png = os.path.join(self.tmp, f"podglad-{token}.png")
                engine.to_png(img, png, ("-vf", f"scale={size}:{size}:force_original_aspect_ratio=decrease"))
            except (AppError, Stopped, OSError, ValueError) as e:
                img, err = None, str(e) or tr("Nie udało się")
            self.app.ui.put(("call", lambda: not self.closed and token == self.token and self.ready(img, png, err)))
        threading.Thread(target=work, daemon=True).start()

    def ready(self, img, png, err):
        if err:
            self.l_info.configure(text=err, fg=C_YELLOW)
            return
        self.img = img
        pic = tk.PhotoImage(file=png)
        self.l_img.configure(image=pic, text="")
        self.l_img.image = pic
        w, h = jpg_size(img)
        self.l_info.configure(text=f"{w}×{h}" + (tr(", mały obrazek, może być nieostry") if min(w, h) < 300 else ""), fg=C_MUTED)
        self.b_ok.configure(state="normal")

    def save(self):
        if not self.img or self.e.get().strip() != self.text:
            return
        app, img, tmp, ids = self.app, self.img, self.tmp, self.ids
        self.kept = True                                 # obrazek jest jeszcze potrzebny, sprząta po sobie na końcu
        self.close()
        app.by_hand(ids, tr("Wstawiam własną okładkę"), lambda path: Engine(app.settings).set_own(path, img),
                    tr("Własna okładka wstawiona"), True, skip=False, end=lambda: shutil.rmtree(tmp, ignore_errors=True))


def jpg_size(path):
    with open(path, "rb") as f:
        b = f.read()
    i = 2
    while i + 9 < len(b) and b[i] == 0xFF:
        if 0xC0 <= b[i + 1] <= 0xC3:
            return int.from_bytes(b[i + 7:i + 9], "big"), int.from_bytes(b[i + 5:i + 7], "big")
        i += 2 + int.from_bytes(b[i + 2:i + 4], "big")
    return 0, 0


class Tags(Dialog):
    """Co jest zapisane w pliku teraz, a co było przed zmianami programu. Jeden plik: szczegóły, kilka: tabela."""

    def __init__(self, app, paths):
        self.one, self.closed = len(paths) == 1, False
        super().__init__(app, tr("Tagi") if self.one else tr("Tagi ({})", len(paths)), 860 if self.one else 1080, 360 if self.one else 540)
        name = os.path.basename(paths[0]) if self.one else tr("Zielone: program zmienił nazwę albo tagi. Kolumna „Było” pokazuje poprzednie.")
        label(self, name, size=11 if self.one else 9, bold=self.one, wraplength=app.px(820)).pack(fill="x", padx=14, pady=(12, 6))
        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=14, pady=12)
        self.b_close = button(foot, tr("Zamknij"), self.close, primary=True)
        self.b_close.pack(side="right")
        self.l_status = label(foot, tr("Czytam tagi… 0%"), C_MUTED, 9)
        self.l_status.pack(side="left", fill="x", expand=True)
        mid = tk.Frame(self, bg=C_CARD)
        mid.pack(fill="both", expand=True, padx=14)
        cols = (("#0", "", 110), ("now", tr("Teraz"), 360), ("old", tr("Przed zmianą"), 350)) if self.one else \
               (("#0", tr("Plik"), 320), ("artist", tr("Wykonawca"), 190), ("title", tr("Tytuł"), 230), ("old", tr("Było"), 290))
        self.tree = ttk.Treeview(mid, style="Small.Treeview", columns=[c[0] for c in cols[1:]], selectmode="browse")
        for col, text, w in cols:
            self.tree.heading(col, text=text, anchor="w")
            self.tree.column(col, width=app.px(w), stretch=col != "#0" or not self.one, anchor="w")
        sb = ttk.Scrollbar(mid, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("changed", foreground=C_GREEN)
        self.tree.tag_configure("error", foreground=C_RED)
        self.rows = {}
        if not self.one:
            for path in paths:
                self.rows[path] = self.tree.insert("", "end", text="  " + os.path.basename(path), values=("…", "", ""))
        self.changed = self.count = 0
        threading.Thread(target=self.work, args=(paths,), daemon=True).start()

    def close(self):
        self.closed = True
        super().close()

    def work(self, paths):
        engine = Engine(self.app.settings)

        def read(path):
            if self.closed:
                return
            try:
                info, err = engine.read_mp3(path), ""
            except (AppError, Stopped, OSError) as e:
                info, err = None, str(e) or tr("Nie da się odczytać")
            self.app.ui.put(("call", lambda: not self.closed and self.show(path, info, err, len(paths))))
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(read, paths))

    def show(self, path, info, err, total):
        self.count += 1
        old = self.app.history.get(path)
        tags = info["tags"] if info else {}
        artist, title = tags.get("artist") or "", tags.get("title") or ""
        changed = bool(info and old)
        self.changed += changed
        if self.one:
            self.fill(path, info, old, artist, title)
        else:
            was = ""
            if changed:
                was = f"{old['artist'] or tr('(brak)')} – {old['title'] or tr('(brak)')}" if (old["artist"], old["title"]) != (artist, title) else tr("tagi takie same")
                if old["name"] != os.path.basename(path):
                    was += f"   [{old['name']}]"
            self.tree.item(self.rows[path], tags=("error",) if err else ("changed",) if changed else (),
                           values=(err, "", "") if err else (artist or tr("(brak)"), title or tr("(brak)"), was))
        if self.count < total:
            text = tr("Czytam tagi… {}%", self.count * 100 // total)
        elif self.one:
            text = err or (tr("Zielone: zmienione przez program") if old else tr("Program nie ma zapisanych zmian tego pliku (pamięta je od wersji 1.9)"))
        else:
            text = tr("Zmienione przez program: {} z {}", self.changed, total)
        self.l_status.configure(text=text, fg=C_RED if self.one and err else C_MUTED)

    def fill(self, path, info, old, artist, title):
        if not info:
            return
        tags, dur = info["tags"], int(info["duration"] or 0)
        cover = (tr("własna, wstawiona ręcznie") if info["own"] else tr("oficjalna") if info["official"] else tr("jest, zwykła (np. z YouTube)")) if info["cover"] else tr("brak")
        link = tags.get("purl") or (tags.get("comment") if youtube_id(tags.get("comment")) else "")
        rows = [(tr("Nazwa pliku"), os.path.basename(path), old and old["name"]), (tr("Wykonawca"), artist, old and old["artist"]),
                (tr("Tytuł"), title, old and old["title"]), ("Album", tags.get("album"), None), (tr("Rok"), tags.get("date"), None),
                ("Link", link, None), (tr("Okładka"), cover, None),
                (tr("Dźwięk"), f"{info['kbps']} kb/s, {dur // 60}:{dur % 60:02d}", None)]
        for n, (what, now, was) in enumerate(rows):
            if n > 2 and not now:
                continue
            diff = was is not None and was != (now or "")
            self.tree.insert("", "end", text=what, values=(now or tr("(brak)"), (was or tr("(brak)")) if diff else ""),
                             tags=("changed",) if diff else ())


class Duplicates(Dialog):
    """Lista dubli: w każdej grupie coś zostaje, reszta idzie do Kosza."""

    def __init__(self, app, paths):
        super().__init__(app, tr("Duble"), 1040, 580)
        self.engine = Engine(dict(app.settings))
        self.groups, self.rows, self.busy = [], {}, True
        self.prefer = tk.StringVar(self, value="quality")
        self.clean = tk.BooleanVar(self, value=True)

        top = tk.Frame(self, bg=C_BG)
        top.pack(fill="x", padx=14, pady=(12, 6))
        label(top, tr("Zostawiaj:"), C_MUTED).pack(side="left", padx=(0, 6))
        for val, text in (("quality", tr("lepszą jakość (wyższe kb/s)")), ("small", tr("mniejszy plik"))):
            tk.Radiobutton(top, text=text, value=val, variable=self.prefer, command=self.choose_all, bg=C_BG, fg=C_TEXT,
                           selectcolor=C_INPUT, activebackground=C_BG, activeforeground=C_TEXT, highlightthickness=0,
                           bd=0, font=(FONT, 10), cursor="hand2").pack(side="left", padx=(0, 12))
        label(top, tr("Klik w plik: zostaje / do Kosza.  Dwuklik: posłuchaj."), C_MUTED, 9).pack(side="right")

        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=14, pady=(4, 12))
        row = tk.Frame(foot, bg=C_BG)
        row.pack(fill="x")
        self.l_status = label(row, tr("Szukam plików…"), bold=True)
        self.l_status.pack(side="left", fill="x", expand=True)
        self.l_pct = label(row, "", C_ACCENT, bold=True)
        self.l_pct.pack(side="right")
        self.bar = ttk.Progressbar(foot, maximum=100)
        self.bar.pack(fill="x", pady=(4, 8))
        row = tk.Frame(foot, bg=C_BG)
        row.pack(fill="x")
        check(row, tr("Popraw nazwy tych, co zostają: bez „(2)” i pełniejsza nazwa z pary"), self.clean, self.redraw).pack(side="left")
        self.b_go = button(row, tr("Przenieś do Kosza"), self.go, primary=True)
        self.b_go.configure(state="disabled")
        self.b_go.pack(side="right")
        button(row, tr("Zamknij"), self.close).pack(side="right", padx=8)

        mid = tk.Frame(self, bg=C_CARD)
        mid.pack(fill="both", expand=True, padx=14)
        self.tree = ttk.Treeview(mid, style="Small.Treeview", columns=("what", "sound", "kbps", "dur", "size", "date", "cover"), selectmode="browse")
        for col, text, w, st in (("#0", tr("Plik"), 380, True), ("what", tr("Co z nim"), 80, False), ("sound", tr("Dźwięk"), 125, False), ("kbps", "kb/s", 55, False),
                                 ("dur", tr("Długość"), 65, False), ("size", tr("Rozmiar"), 75, False), ("date", tr("Data"), 85, False),
                                 ("cover", tr("Okładka"), 65, False)):
            self.tree.heading(col, text=text, anchor="w")
            self.tree.column(col, width=app.px(w), stretch=st, anchor="w")
        sb = ttk.Scrollbar(mid, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("group", foreground=C_MUTED)
        self.tree.tag_configure("keep", foreground=C_GREEN)
        self.tree.tag_configure("trash", foreground=C_RED)
        self.tree.tag_configure("other", foreground=C_YELLOW)
        self.tree.bind("<ButtonRelease-1>", self.on_click)
        self.tree.bind("<space>", lambda _e: self.toggle(self.tree.focus()))
        self.tree.bind("<Double-1>", self.on_double)
        threading.Thread(target=self.scan, args=(paths,), daemon=True).start()

    def call(self, fn):
        self.app.ui.put(("call", lambda: self.winfo_exists() and fn()))

    def progress(self, pct, text):
        self.l_status.configure(text=text)
        self.l_pct.configure(text=f"{pct}%")
        self.bar["value"] = pct

    # --- szukanie
    def scan(self, paths):
        files = list(dict.fromkeys(collect_mp3(paths)))
        done, out, bad = 0, [], 0

        def read(path):
            try:
                info, st = self.engine.read_mp3(path), os.stat(path)
            except (AppError, OSError):              # program mógł w tej chwili podmienić plik albo zmienić mu nazwę
                time.sleep(0.5)
                path = self.app.current(path)
                info, st = self.engine.read_mp3(path), os.stat(path)
            url = Engine._from_tags(info["tags"])
            return {"path": path, "vid": youtube_id(url), "duration": info["duration"], "kbps": info["kbps"],
                    "cover": info["cover"], "size": st.st_size, "mtime": st.st_mtime}
        try:
            with ThreadPoolExecutor(4) as pool:
                for fut in as_completed([pool.submit(read, f) for f in files]):
                    try:
                        out.append(fut.result())
                    except (AppError, OSError):
                        bad += 1
                    done += 1
                    if done % 5 == 0 or done == len(files):
                        self.call(lambda n=done: self.progress(n * 60 // len(files),
                                                               tr("Czytam pliki: {} z {}", n, len(files))))
        except Stopped:
            return
        out.sort(key=lambda f: f["path"].casefold())
        groups = find_duplicates(out)
        todo, prints = [f["path"] for g in groups for f in g], {}
        try:
            with ThreadPoolExecutor(4) as pool:
                jobs = {pool.submit(self.engine.raw_print, p): p for p in todo}
                for n, fut in enumerate(as_completed(jobs), 1):
                    try:
                        prints[jobs[fut]] = fut.result()
                    except AppError:
                        pass
                    self.call(lambda n=n: self.progress(60 + n * 39 // len(todo),
                                                        tr("Porównuję dźwięk: {} z {}", n, len(todo))))
        except Stopped:
            return
        compared = any(prints.values())
        for g in groups:
            sets = sound_groups(g, prints) if compared else [g]
            for n, q in enumerate(sets):
                for f in q:
                    f["set"] = n
                    f["sound"] = tr("nie sprawdzony") if not prints.get(f["path"]) else (
                        tr("ten sam") if len(sets) == 1 else tr("wersja {}", n + 1))
                    f["other"] = len(sets) > 1
        self.call(lambda: self.show(groups, len(files), bad))

    def show(self, groups, total, bad):
        self.groups, self.busy = groups, False
        self.note = tr("sprawdzone: {}", total) + (tr(", nie dało się odczytać: {}", bad) if bad else "")
        for n, g in enumerate(groups):
            gid = self.tree.insert("", "end", iid=f"g{n}", text=" " + base_name(g[0]["path"]), open=True, tags=("group",),
                                   values=("",) * 7)
            for f in g:
                iid = self.tree.insert(gid, "end", text=" " + os.path.basename(f["path"]))
                self.rows[iid] = f
        self.choose_all()

    def choose_all(self):
        if self.busy:
            return
        for g in self.groups:
            for n in {f["set"] for f in g}:              # z każdej wersji nagrania zostaje jedna
                q = [f for f in g if f["set"] == n]
                best = best_copy(q, self.prefer.get())
                for i, f in enumerate(q):
                    f["keep"] = i == best
        self.redraw()

    def redraw(self):
        for iid, f in self.rows.items():
            self.tree.item(iid, tags=("trash" if not f["keep"] else "other" if f["other"] else "keep",), values=(
                tr("Zostaje") if f["keep"] else tr("Do Kosza"), f["sound"], f["kbps"] or "?", fmt_time(f["duration"]),
                f"{f['size'] / 1e6:.1f} MB", time.strftime("%d.%m.%Y", time.localtime(f["mtime"])),
                tr("jest") if f["cover"] else tr("brak")))
        for gid in self.tree.get_children():             # nagłówek grupy = nazwa, która zostanie
            g = [self.rows[i] for i in self.tree.get_children(gid)]
            kept = [f for f in g if f["keep"]]
            self.tree.item(gid, text=" " + (full_name(kept[0], g) if kept and self.clean.get() else
                                            base_name((kept or g)[0]["path"])))
        trash = [f for f in self.rows.values() if not f["keep"]]
        size = sum(f["size"] for f in trash) / 1e6
        differ = sum(any(f["other"] for f in g) for g in self.groups)
        if self.groups:
            self.progress(100, tr("Duble: {}, do Kosza: {}, {:.0f} MB", len(self.groups), plural(len(trash), 'plik', 'pliki', 'plików'), size) + (tr(", z różnym dźwiękiem: {}", differ) if differ else "") + f", {self.note}")
        else:
            self.progress(100, tr("Nie ma dubli, {}", self.note))
        self.b_go.configure(state="normal" if trash else "disabled",
                            text=tr("Przenieś do Kosza ({})", len(trash)) if trash else tr("Przenieś do Kosza"))

    # --- wybór
    def on_click(self, e):
        if self.tree.identify_region(e.x, e.y) in ("cell", "tree") and self.click_ok:
            self.before = [(f, f["keep"]) for f in self.rows.values() if "keep" in f]
            self.toggle(self.tree.identify_row(e.y))
        self.click_ok = True
    click_ok, before = True, ()

    def on_double(self, e):
        """Pierwszy klik dwukliku już przełączył wybór, więc go cofamy i puszczamy plik."""
        iid = self.tree.identify_row(e.y)
        f = self.rows.get(iid)
        if f and not self.busy:
            for x, keep in self.before:
                x["keep"] = keep
            self.redraw()
            self.click_ok = False
            try:
                os.startfile(f["path"])
            except (OSError, AttributeError) as err:
                self.l_status.configure(text=tr("Nie da się otworzyć: {}", err))
        return "break"

    def toggle(self, iid):
        f = self.rows.get(iid)
        if not f or self.busy:
            return
        group = [self.rows[i] for i in self.tree.get_children(self.tree.parent(iid))]
        others = [x for x in group if x is not f]
        if f["keep"] and not any(x["keep"] for x in others):
            max(others, key=lambda x: (x["kbps"], x["size"]))["keep"] = True      # coś zawsze musi zostać
        f["keep"] = not f["keep"]
        self.redraw()

    # --- usuwanie
    def go(self):
        trash = [(iid, f) for iid, f in self.rows.items() if not f["keep"]]
        if self.busy or not trash or not messagebox.askyesno(
                tr("Duble"), tr("Przenieść do Kosza {}?\n\nZ każdej grupy zostaje co najmniej jeden plik. Do czasu opróżnienia Kosza można je przywrócić.", plural(len(trash), 'plik', 'pliki', 'plików')), parent=self):
            return
        self.busy = True
        self.b_go.configure(state="disabled")
        clean = self.clean.get()
        groups = [[self.rows[i] for i in self.tree.get_children(g)] for g in self.tree.get_children()]

        def work():
            gone, errors, renamed = [], [], []
            for n, (iid, f) in enumerate(trash, 1):
                if self.engine.stop.is_set():
                    break
                self.call(lambda n=n, f=f: self.progress(n * 100 // len(trash), tr("Do Kosza: ") + os.path.basename(f["path"])))
                group = next(g for g in groups if f in g)
                for x in group:                          # w tle mogła się zmienić nazwa
                    x["path"] = self.app.current(x["path"])
                try:
                    if not self.app.claim(f["path"]):
                        raise OSError(tr("plik właśnie się zapisuje, spróbuj za chwilę"))
                    if not any(x["keep"] and os.path.isfile(x["path"]) for x in group):
                        raise OSError(tr("nie ma już pliku, który miał zostać"))
                    to_trash(f["path"])
                    gone.append(f)
                except OSError as e:
                    errors.append(f"{os.path.basename(f['path'])}: {e}")
                    self.app.ui.put(("call", lambda p=f["path"]: self.app.requeue(p)))
            for g in groups if clean else []:
                if not any(f in gone for f in g):
                    continue
                for f in g:
                    want = os.path.join(os.path.dirname(f["path"]), full_name(f, g) + ".mp3")
                    if f["keep"] and want != f["path"] and not os.path.exists(want):
                        if not self.app.claim(f["path"]):
                            continue
                        try:
                            os.rename(f["path"], want)
                            renamed.append((f, f["path"], want))
                        except OSError as e:
                            errors.append(tr("{}: nazwa bez zmian ({})", os.path.basename(f['path']), e.strerror or e))
            # lista w głównym oknie ma się zgadzać nawet wtedy, gdy to okno zostało zamknięte
            self.app.ui.put(("call", lambda: self.finish(gone, renamed, errors)))
        threading.Thread(target=work, daemon=True).start()

    def finish(self, gone, renamed, errors):
        app = self.app
        for f in gone:
            app.forget(f["path"])
        for f, old, new in renamed:
            f["path"] = new
            iid = app.by_path.get(os.path.normcase(old))
            if iid:
                app.renamed(iid, new)
                app.requeue(new)
        app.refresh()
        if not self.winfo_exists():
            return
        self.busy = False
        for iid, f in list(self.rows.items()):
            if f in gone:
                del self.rows[iid]
                self.tree.delete(iid)
            else:
                self.tree.item(iid, text=" " + os.path.basename(f["path"]))
        for g in self.tree.get_children():
            left = self.tree.get_children(g)
            if len(left) < 2:
                for iid in left:
                    del self.rows[iid]
                self.tree.delete(g)
        self.groups = [[self.rows[i] for i in self.tree.get_children(g)] for g in self.tree.get_children()]
        self.redraw()
        self.l_status.configure(text=tr("W Koszu: {}, {:.0f} MB", plural(len(gone), 'plik', 'pliki', 'plików'), sum(f['size'] for f in gone) / 1e6) +
                                     (tr(", poprawione nazwy: {}", len(renamed)) if renamed else "") +
                                     (tr(", nieudane: {}", len(errors)) if errors else ""))
        if errors:
            messagebox.showwarning(tr("Duble"), tr("Nie udało się:\n\n") + "\n".join(errors[:15]), parent=self)

    def close(self):
        self.engine.stop_all()
        super().close()


class Settings(Dialog):
    def __init__(self, app):
        super().__init__(app, tr("Ustawienia"), 660, 720)
        s = app.settings
        body = tk.Frame(self, bg=C_BG)
        body.pack(fill="both", expand=True, padx=16, pady=12)
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(0, 6))
        label(row, tr("Język:"), C_MUTED).pack(side="left", padx=(2, 10))
        self.lang = tk.StringVar(self, value=LANG["code"])
        for code, name in LANGS:
            tk.Radiobutton(row, text=name, value=code, variable=self.lang, bg=C_BG, fg=C_TEXT, selectcolor=C_INPUT, activebackground=C_BG,
                           activeforeground=C_TEXT, highlightthickness=0, bd=0, font=(FONT, 10), cursor="hand2").pack(side="left", padx=(0, 12))
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(0, 6))
        label(row, tr("Wygląd:"), C_MUTED).pack(side="left", padx=(2, 10))
        self.theme = tk.StringVar(self, value=s["theme"] if s["theme"] in THEMES else "auto")
        for code, name in (("auto", tr("jak w Windowsie")), ("light", tr("jasny")), ("dark", tr("ciemny"))):
            tk.Radiobutton(row, text=name, value=code, variable=self.theme, bg=C_BG, fg=C_TEXT, selectcolor=C_INPUT, activebackground=C_BG,
                           activeforeground=C_TEXT, highlightthickness=0, bd=0, font=(FONT, 10), cursor="hand2").pack(side="left", padx=(0, 12))
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(0, 6))
        label(row, tr("Tekst:"), C_MUTED).pack(side="left", padx=(2, 10))
        self.text = tk.IntVar(self, value=s["text"] if s["text"] in TEXT_SIZES else 100)
        for size, name in TEXT_SIZES.items():
            tk.Radiobutton(row, text=tr(name), value=size, variable=self.text, bg=C_BG, fg=C_TEXT, selectcolor=C_INPUT, activebackground=C_BG,
                           activeforeground=C_TEXT, highlightthickness=0, bd=0, font=(FONT, 10), cursor="hand2").pack(side="left", padx=(0, 12))
        self.vars = {}
        for key, text in (("titles", tr("Poprawiaj tytuł i wykonawcę w tagach")),
                          ("safe", tr("Bezpiecznie: nie ruszaj tagów, które już wyglądają dobrze")),
                          ("rename", tr("Zmieniaj też nazwę pliku na ten tytuł")),
                          ("shazam", tr("Gdy nie ma pewności, rozpoznawaj utwór: AcoustID, potem Shazam (do 15 minut)")),
                          ("fill", tr("Dopisuj link i tytuł także do plików, które mają już okładkę")),
                          ("official", tr("Najpierw szukaj oficjalnej okładki (Deezer), a dopiero potem w YouTube")),
                          ("cookies", tr("Gdy YouTube odmawia, użyj ciasteczek z Firefoksa (yt-dlp)")),
                          ("replace", tr("Tryb wymuszony: wszystkie okładki od nowa, także dobre (tylko na jeden Start)")),
                          ("close_ok", tr("Zamknij program, gdy wszystko się uda"))):
            v = self.vars[key] = tk.BooleanVar(self, value=s[key])
            check(body, text, v).pack(anchor="w", pady=1)
        self.entries = {}
        for key, name in (("ytdlp", "yt-dlp.exe"), ("ffmpeg", "ffmpeg.exe")):
            auto = Engine({**s, key: ""}).tool(key)
            label(body, tr("{}   (puste = sam znajdzie; teraz: {})", name, auto or tr('nie znaleziono')),
                  C_MUTED if auto else C_YELLOW, 9).pack(fill="x", pady=(12, 2))
            row = tk.Frame(body, bg=C_BG)
            row.pack(fill="x")
            e = self.entries[key] = self.entry(row, s[key])
            e.pack(side="left", fill="x", expand=True, ipady=5)
            button(row, tr("Wskaż…"), lambda k=key, n=name: self.pick(k, n)).pack(side="left", padx=(8, 0))
        keys = tk.Frame(body, bg=C_BG)
        keys.pack(fill="x", pady=(12, 0))
        self.keys = {}
        for col, (key, text, url) in enumerate((
                ("acoustid", tr("AcoustID: klucz aplikacji"), "https://acoustid.org/new-application"),
                ("acoustid_user", tr("AcoustID: klucz użytkownika"), "https://acoustid.org/api-key"))):
            keys.columnconfigure(col, weight=1, uniform="k")
            f = tk.Frame(keys, bg=C_BG)
            f.grid(row=0, column=col, sticky="ew", padx=(0, 8) if col == 0 else 0)
            label(f, text, C_MUTED, 9).pack(fill="x", pady=(0, 2))
            e = self.keys[key] = self.entry(f, s[key])
            e.pack(side="left", fill="x", expand=True, ipady=5)
            button(f, tr("Weź klucz"), lambda u=url: webbrowser.open(u)).pack(side="left", padx=(6, 0))
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(8, 0))
        self.b_check = button(row, tr("Sprawdź klucze"), self.check_keys)
        self.b_check.pack(side="left")
        self.l_check = label(row, tr("Puste = bez AcoustID"), C_MUTED, 9, wraplength=app.px(460))
        self.l_check.pack(side="left", padx=10)
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(18, 0))
        self.l_menu = label(row, "")
        self.l_menu.pack(side="left")
        self.b_del = button(row, tr("Usuń wpis"), self.remove)
        self.b_del.pack(side="right")
        self.b_add = button(row, tr("Dodaj wpis"), self.install)
        self.b_add.pack(side="right", padx=8)
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(8, 0))
        n = len(app.skipped.files)
        self.l_skip = label(row, tr("Oznaczone „nic więcej się nie da”: {}", n), C_TEXT if n else C_MUTED)
        self.l_skip.pack(side="left")
        self.b_skip = button(row, tr("Cofnij wszystkie"), self.unskip)
        self.b_skip.configure(state="normal" if n else "disabled")
        self.b_skip.pack(side="right")
        row = tk.Frame(body, bg=C_BG)
        row.pack(fill="x", pady=(8, 0))
        size = app.covers.size()
        self.l_old = label(row, tr("Kopie oryginalnych okładek: {} ({:.0f} MB)", len(app.covers.items), size / 1e6), C_TEXT if size else C_MUTED)
        self.l_old.pack(side="left")
        self.b_old = button(row, tr("Usuń kopie"), self.clear_old)
        self.b_old.configure(state="normal" if size else "disabled")
        self.b_old.pack(side="right")
        foot = tk.Frame(self, bg=C_BG)
        foot.pack(side="bottom", fill="x", padx=16, pady=12)
        button(foot, tr("Zapisz"), self.save, primary=True).pack(side="right")
        button(foot, tr("Anuluj"), self.close).pack(side="right", padx=8)
        button(foot, tr("Otwórz log"), self.open_log).pack(side="left")
        self.show_menu_state()

    def unskip(self):
        n = len(self.app.skipped.files)
        if not messagebox.askyesno(APP_TITLE, tr("Znowu szukać dla {} oznaczonych jako załatwione?\n\nPrzy następnym Starcie program sprawdzi je od nowa.", plural(n, 'pliku', 'plików', 'plików')), parent=self):
            return
        try:
            self.app.unskip_all()
        except OSError as e:
            messagebox.showerror(APP_TITLE, tr("Nie udało się zapisać:\n{}", e.strerror or e), parent=self)
            return
        self.l_skip.configure(text=tr("Oznaczone „nic więcej się nie da”: 0"), fg=C_MUTED)
        self.b_skip.configure(state="disabled")

    def clear_old(self):
        if messagebox.askyesno(APP_TITLE, tr("Usunąć kopie oryginalnych okładek?\n\nOkładki w plikach zostają, ale nie da się już wrócić do starych."),
                               parent=self):
            self.app.covers.clear()
            self.l_old.configure(text=tr("Kopie oryginalnych okładek: 0"), fg=C_MUTED)
            self.b_old.configure(state="disabled")

    def open_log(self):
        path = self.app.log.path
        if not os.path.isfile(path):
            messagebox.showinfo(APP_TITLE, tr("Log jest jeszcze pusty, pojawi się po pierwszym Starcie."), parent=self)
        elif WIN:
            subprocess.Popen(["notepad.exe", path])

    def check_keys(self):
        vals = {k: e.get().strip() for k, e in self.keys.items()}
        if not vals["acoustid"]:
            self.l_check.configure(text=tr("Wklej klucz aplikacji"), fg=C_YELLOW)
            return
        self.b_check.configure(state="disabled")
        self.l_check.configure(text=tr("Pytam AcoustID…"), fg=C_ACCENT)
        eng, ui = Engine({**self.app.settings, **vals}), self.app.ui

        def work():
            try:                                     # przykładowy utwór z dokumentacji AcoustID
                eng.ask_acoustid({"trackid": "9ff43b6a-4f16-427c-93c2-92307ca505e0", "meta": "recordingids"})
                res = ((tr("Klucze działają"), C_GREEN) if vals["acoustid_user"] else
                       (tr("Klucz aplikacji działa. Od 1 stycznia potrzebny będzie też klucz użytkownika"), C_YELLOW))
            except AppError as e:
                res = str(e), C_RED
            except Exception as e:
                res = f"{type(e).__name__}: {e}", C_RED

            def show():
                if self.winfo_exists():
                    self.b_check.configure(state="normal")
                    self.l_check.configure(text=res[0], fg=res[1])
            ui.put(("call", show))
        threading.Thread(target=work, daemon=True).start()

    def pick(self, key, name):
        p = filedialog.askopenfilename(parent=self, title=tr("Wskaż {}", name), filetypes=[(name, name), (tr("Programy"), "*.exe")])
        if p:
            self.entries[key].delete(0, "end")
            self.entries[key].insert(0, os.path.normpath(p))

    def show_menu_state(self):
        st = menu_state()
        self.l_menu.configure(text={"ok": tr("Prawy klik: dodany"), "none": tr("Prawy klik: nie dodany"),
                                    "other": tr("Prawy klik: wskazuje inny plik")}[st],
                              fg={"ok": C_GREEN, "none": C_MUTED, "other": C_YELLOW}[st])
        self.b_add.configure(state="disabled" if st == "ok" or not WIN else "normal")
        self.b_del.configure(state="disabled" if st == "none" else "normal")

    def install(self):
        self.app.install_menu()
        self.show_menu_state()

    def remove(self):
        try:
            menu_remove()
        except OSError as e:
            messagebox.showerror(APP_TITLE, tr("Nie udało się usunąć wpisu:\n{}", e), parent=self)
        self.show_menu_state()

    def save(self):
        for key, e in self.entries.items():
            p = e.get().strip().strip('"')
            if p and not os.path.isfile(p):
                messagebox.showwarning(APP_TITLE, tr("Nie ma takiego pliku:\n{}", p), parent=self)
                return
            self.app.settings[key] = p
        for key, e in self.keys.items():
            self.app.settings[key] = e.get().strip()
        for key, v in self.vars.items():
            self.app.settings[key] = bool(v.get())
        self.app.settings["lang"], self.app.settings["theme"] = self.lang.get(), self.theme.get()
        resized = self.app.settings["text"] != self.text.get()
        self.app.settings["text"] = self.text.get()
        save_settings(self.app.settings)
        if resized:
            messagebox.showinfo(APP_TITLE, tr("Rozmiar tekstu zmieni się po ponownym uruchomieniu programu."), parent=self)
        self.close()
        self.app.set_language(self.lang.get())
        self.app.set_theme(system_theme() if self.theme.get() == "auto" else self.theme.get())


def main():
    paths = [os.path.abspath(p) if not p.endswith('"') else p for p in sys.argv[1:]]
    sock = open_server()
    if sock is None and send_to_running(paths):
        return
    if WIN:
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("nyorbee." + APP_NAME)      # osobny przycisk na pasku, nie Pythona
            ctypes.windll.shcore.SetProcessDpiAwareness(2)      # 2: ostro na każdym monitorze, także przy różnym skalowaniu
        except Exception:
            pass
    menu_migrate()
    root, dnd = make_root()
    App(root, paths, sock, dnd)
    root.mainloop()


if __name__ == "__main__":
    main()
