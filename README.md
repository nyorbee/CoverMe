# Cover me!

**Puts cover art into the MP3 files you already have, and tidies up their tags and names.**

Got a folder of music with no covers, video stills instead of artwork, or tags like *"Artist – Title (Official Video)"*? Drop it on the window and press Start. Cover me! looks for the official cover first and falls back to the YouTube thumbnail when there isn't one.

![Cover me!](docs/screenshots/main_en.png)

🇵🇱 [Polska wersja niżej](#-po-polsku)

## Features

- **Official covers first** – looks up the single or album artwork on Deezer, then uses the YouTube thumbnail.
- **Finds the right song** – by the link saved in the file, the file name and length, and, when that isn't enough, by sound (AcoustID, Shazam). When it isn't sure, it asks you instead of guessing.
- **Fixes tags and names** – artist and title in the right fields, no track numbers or "Official Video" clutter. Tags that already look good are left alone. Broken Polish letters from old files (`pocz¹tku`) are repaired.
- **Changes can be undone** – restore the old name and tags, or the original cover, from the right-click menu.
- **Your own cover** – from a file or an image link, for one file or many at once.
- **Finds duplicates** – compares the audio within each folder and keeps the better copy. The rest goes to the Recycle Bin.
- **Audio is never re-encoded** – and after every save the program checks that the sound still matches before replacing the file.
- **MP3 and FLAC** – FLAC files only get the cover; their tags and names are not touched.
- **Explorer right-click menu**, drag and drop, search, sorting, a plain-text log.
- **List or covers** – a sortable list, or your music as a shelf of covers.
- **Light and dark theme**, following Windows by default, and four text sizes.
- **English and Polish** interface.

| Light theme | Shelf of covers |
|---|---|
| ![Light theme](docs/screenshots/light_en.png) | ![Shelf of covers](docs/screenshots/covers_en.png) |

| Right-click menu | What was changed |
|---|---|
| ![Menu](docs/screenshots/menu_en.png) | ![Tags](docs/screenshots/tags_en.png) |

| Duplicates | Custom cover |
|---|---|
| ![Duplicates](docs/screenshots/duplicates_en.png) | ![Custom cover](docs/screenshots/custom_en.png) |

## Requirements

- Windows 10 / 11 (64-bit)
- [ffmpeg](https://www.gyan.dev/ffmpeg/builds/) – the *full* build is recommended, because it can also fingerprint audio
- [yt-dlp](https://github.com/yt-dlp/yt-dlp/releases/latest)

Neither is bundled. Put `ffmpeg.exe` and `yt-dlp.exe` next to `CoverMe.exe`, or point to them in Settings.

## Download and use

1. Download `CoverMe.exe` from [Releases](../../releases/latest). There is nothing to install.
2. Drop files or folders on the window. Nothing happens until you press **Start**.
3. Files marked in yellow need your decision: accept the suggestion or pick another cover.

Try it on a copy of a few files first. Windows SmartScreen may warn you because the exe is not signed. Click *More info → Run anyway*.

Useful options:

- **Replace covers with official ones if found** (main window) – also upgrades files that already have a cover.
- **Also rename the file to match** and **Add the link and title also to files that already have a cover** (Settings) – both are off by default.
- **AcoustID** – optional, but recommended. It makes identifying songs by sound much faster, see below.

Settings, the log, the undo history and copies of original covers (up to 1.5 GB) are stored in `%APPDATA%\nyorbee\CoverMe`.

## Faster identification with AcoustID (recommended)

Without a key, songs are identified by sound with Shazam only. Shazam limits how often it can be asked, so the program waits at least 3 seconds between requests and pauses for a few minutes when the limit is hit. With a large folder that takes a while.

With AcoustID keys the program asks AcoustID first, which allows about 3 requests per second, and uses Shazam only for what AcoustID doesn't know. The keys are free for non-commercial use:

1. Open Settings and click **Get key** next to *AcoustID: application key*. This opens [acoustid.org/new-application](https://acoustid.org/new-application).
2. Sign in with MusicBrainz, Google or an email link. No separate password is needed.
3. Register an application under any name, e.g. `Cover me`, and copy its API key into the **application key** field.
4. Click **Get key** next to *AcoustID: user key* ([acoustid.org/api-key](https://acoustid.org/api-key)) and copy that key into the **user key** field. From 1 January 2027 AcoustID requires it for every lookup.
5. Click **Check keys**, then **Save**.

This needs ffmpeg with chromaprint (the *full* build has it) or `fpcalc.exe` next to it. The keys are stored only on your computer, so don't share them.

## What goes online

Your music files are never uploaded. The program sends artist and title searches to Deezer and YouTube. When it isn't sure what a song is, it also sends an audio fingerprint to AcoustID (only with your key) and Shazam. You can turn that off in Settings.

If a thumbnail or the artist can't be read directly, the program runs yt-dlp. A link stored in a file is only passed on when it points to a known music or video site such as YouTube, SoundCloud or Bandcamp.

**Firefox cookies are off by default.** If YouTube refuses to answer, you can turn on **If YouTube refuses, use Firefox cookies (yt-dlp)** in Settings. yt-dlp then reads your Firefox cookies on your computer and uses them only for YouTube links, and only after an attempt without them has failed.

The Shazam lookup uses an unofficial interface, so it may stop working at any time.

## Building from source

```
pip install -r requirements.txt nuitka
```

```
python -m nuitka --onefile --remove-output --onefile-tempdir-spec="{CACHE_DIR}/{COMPANY}/{PRODUCT}/{VERSION}" --onefile-cache-mode=cached --windows-console-mode=disable --enable-plugin=tk-inter --user-package-configuration-file=coverme.nuitka-package.config.yml --include-package=shazamio_core --windows-icon-from-ico=coverme.ico --include-data-files=coverme.ico=coverme.ico --include-data-files=created.png=created.png --company-name=nyorbee --product-name=CoverMe --product-version=2.4.5 --output-filename=CoverMe.exe coverme.py
```

You can also just run `pythonw coverme.py`.

## Third-party

- [shazamio-core](https://github.com/shazamio/shazamio-core) and [tkinterdnd2](https://github.com/Eliav2/tkinterdnd2) – MIT License. Full texts are in [licenses](licenses).
- [ffmpeg](https://ffmpeg.org/) and [yt-dlp](https://github.com/yt-dlp/yt-dlp) are separate programs under their own licences and are not included.

Cover me! is not affiliated with or endorsed by Deezer, YouTube, Shazam or AcoustID. Cover art belongs to its respective owners; use it for your personal library.

## License

MIT – see [LICENSE](LICENSE).

---

## 🇵🇱 Po polsku

**Wstawia okładki do plików MP3, które już masz, i porządkuje ich tagi i nazwy.**

Masz folder z muzyką bez okładek, z klatkami z filmów zamiast okładek albo z tagami w stylu *„Wykonawca – Tytuł (Official Video)”*? Przeciągnij go na okno i kliknij Start. Program najpierw szuka oficjalnej okładki, a jak jej nie ma, bierze miniaturkę z YouTube.

![Cover me!](docs/screenshots/main_pl.png)

### Funkcje

- **Najpierw oficjalne okładki** – szuka okładki singla albo albumu w Deezerze, a dopiero potem bierze miniaturkę z YouTube.
- **Znajduje właściwy utwór** – po linku zapisanym w pliku, po nazwie i długości, a gdy to za mało, po dźwięku (AcoustID, Shazam). Gdy nie ma pewności, pyta, zamiast zgadywać.
- **Poprawia tagi i nazwy** – wykonawca i tytuł trafiają na swoje miejsca, a numery i dopiski typu „Official Video” znikają. Dobrych tagów nie rusza. Naprawia też krzaki zamiast polskich liter ze starych plików (`pocz¹tku`).
- **Zmiany da się cofnąć** – starą nazwę i tagi oraz oryginalną okładkę przywrócisz prawym klikiem.
- **Własna okładka** – z pliku albo z linku do obrazka, do jednego pliku albo do wielu naraz.
- **Szuka dubli** – porównuje dźwięk w obrębie folderu i zostawia lepszą kopię. Reszta trafia do Kosza.
- **Nie przekodowuje dźwięku** – a po każdym zapisie sprawdza, czy dalej się zgadza, zanim podmieni plik.
- **MP3 i FLAC** – do FLAC wstawia tylko okładkę, tagów i nazw nie rusza.
- **Prawy klik w Eksploratorze**, przeciąganie plików, wyszukiwanie, sortowanie i zwykły tekstowy log.
- **Lista albo okładki** – zwykła lista z sortowaniem albo muzyka jako półka z okładkami.
- **Jasny i ciemny motyw**, domyślnie taki jak w Windowsie, i cztery rozmiary tekstu.
- **Interfejs po polsku i po angielsku**.

| Jasny motyw | Okładki |
|---|---|
| ![Jasny motyw](docs/screenshots/light_pl.png) | ![Okładki](docs/screenshots/covers_pl.png) |

| Prawy klik | Co się zmieniło |
|---|---|
| ![Menu](docs/screenshots/menu_pl.png) | ![Tagi](docs/screenshots/tags_pl.png) |

| Duble | Własna okładka |
|---|---|
| ![Duble](docs/screenshots/duplicates_pl.png) | ![Własna okładka](docs/screenshots/custom_pl.png) |

### Wymagania

- Windows 10 / 11 (64-bit)
- [ffmpeg](https://www.gyan.dev/ffmpeg/builds/) – najlepiej wersja *full*, bo potrafi też policzyć odcisk dźwięku
- [yt-dlp](https://github.com/yt-dlp/yt-dlp/releases/latest)

Nie są dołączone do programu. Wrzuć `ffmpeg.exe` i `yt-dlp.exe` obok `CoverMe.exe` albo wskaż je w Ustawieniach.

### Pobieranie i użycie

1. Pobierz `CoverMe.exe` z [Releases](../../releases/latest). Nic się nie instaluje.
2. Przeciągnij pliki albo foldery na okno. Nic nie ruszy, dopóki nie klikniesz **Start**.
3. Pliki na żółto czekają na Twoją decyzję: przyjmij propozycję albo wybierz inną okładkę.

Najpierw wypróbuj program na kopii kilku plików. SmartScreen może ostrzec, bo exe nie jest podpisany. Kliknij *Więcej informacji → Uruchom mimo to*.

Przydatne opcje:

- **Podmieniaj obecne okładki na oficjalne, gdy są** (główne okno) – poprawia też pliki, które mają już okładkę.
- **Zmieniaj też nazwę pliku na ten tytuł** i **Dopisuj link i tytuł także do plików, które mają już okładkę** (Ustawienia) – na początku obie są wyłączone.
- **AcoustID** – nieobowiązkowe, ale warto. Rozpoznawanie po dźwięku idzie wtedy dużo szybciej, patrz niżej.

Ustawienia, log, historia zmian i kopie oryginalnych okładek (do 1,5 GB) są w `%APPDATA%\nyorbee\CoverMe`.

### Szybsze rozpoznawanie z AcoustID (polecane)

Bez klucza program rozpoznaje utwory po dźwięku tylko przez Shazam. Shazam ogranicza liczbę zapytań, więc program czeka między nimi co najmniej 3 sekundy, a po trafieniu w limit robi kilka minut przerwy. Przy dużym folderze trochę to trwa.

Z kluczami AcoustID program pyta najpierw AcoustID, gdzie można wysłać około 3 zapytań na sekundę, a Shazama tylko o to, czego AcoustID nie zna. Klucze są darmowe do użytku niekomercyjnego:

1. Otwórz Ustawienia i kliknij **Weź klucz** przy *AcoustID: klucz aplikacji*. Otworzy się [acoustid.org/new-application](https://acoustid.org/new-application).
2. Zaloguj się przez MusicBrainz, Google albo link wysłany na e-mail. Osobne hasło nie jest potrzebne.
3. Zarejestruj aplikację pod dowolną nazwą, np. `Cover me`, i skopiuj jej klucz API do pola **klucz aplikacji**.
4. Kliknij **Weź klucz** przy *AcoustID: klucz użytkownika* ([acoustid.org/api-key](https://acoustid.org/api-key)) i skopiuj ten klucz do pola **klucz użytkownika**. Od 1 stycznia 2027 AcoustID wymaga go przy każdym zapytaniu.
5. Kliknij **Sprawdź klucze**, a potem **Zapisz**.

Potrzebny jest ffmpeg z chromaprint (ma go wersja *full*) albo `fpcalc.exe` obok niego. Klucze są zapisane tylko na Twoim komputerze, więc nikomu ich nie dawaj.

### Co idzie do internetu

Program nigdzie nie wysyła Twoich plików z muzyką. Do Deezera i YouTube trafiają zapytania z wykonawcą i tytułem. Gdy nie ma pewności, co to za utwór, wysyła też odcisk dźwięku do AcoustID (tylko z Twoim kluczem) i Shazama. Możesz to wyłączyć w Ustawieniach.

Gdy miniatury albo wykonawcy nie da się odczytać wprost, program uruchamia yt-dlp. Link zapisany w pliku trafia do niego tylko wtedy, gdy prowadzi do znanego serwisu, np. YouTube, SoundCloud albo Bandcamp.

**Ciasteczka z Firefoksa są domyślnie wyłączone.** Gdy YouTube odmawia odpowiedzi, możesz włączyć w Ustawieniach **Gdy YouTube odmawia, użyj ciasteczek z Firefoksa (yt-dlp)**. yt-dlp czyta wtedy ciasteczka Firefoksa na Twoim komputerze i używa ich tylko przy linkach do YouTube, dopiero po nieudanej próbie bez nich.

Shazam jest odpytywany nieoficjalną drogą, więc może kiedyś przestać działać.

### Licencja

MIT – patrz [LICENSE](LICENSE). Program nie jest powiązany z Deezerem, YouTube, Shazamem ani AcoustID. Okładki należą do ich właścicieli.
