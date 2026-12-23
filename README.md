# ![H# - Programming Language for HackerOS.](https://github.com/HackerOS-Linux-System/H-Sharp/blob/main/images/logo.png)
# H# Language — v1.0

**H#** (H-Sharp) to kompilowany język programowania pisany z myślą o HackerOS — bezpieczny, ekstremalnie szybki, z natywnym wsparciem dla cybersecurity, systemów i narzędzi CLI.

```hsharp
fn main() is
    write("Hello from H#!")
    for i in 1..=10 is
        if i % 2 == 0 is
            write(to_string(i) + " is even")
        end
    end
end
```

---

## Instalacja

### HackerOS
```bash
hacker unpack h#          # kompilator H# (backend C++)
hacker unpack h#-utils    # biblioteka standardowa
```

### Dowolny Linux
```bash
sudo curl -L https://github.com/HackerOS-Linux-System/H-Sharp/releases/download/v1.0/hsharp -o /usr/bin/h#
sudo chmod a+x /usr/bin/h#
```
Biblioteka standardowa (`std/`) trafia do `/usr/lib/HackerOS/H#/std`; skrypt: `wren_cli config/packaging/install.wren` (skrypty projektu są w Wren, patrz `tools/wren-host/README.md`).

### Z kodu źródłowego
Kompilator jest napisany w H# i buduje się sam (bootstrap), potrzebuje istniejącego `h#` w `PATH`, `bit` oraz `g++`:
```bash
bit build                                    # buduje workspace (parser, typecheck, compiler, cli, lsp, runtime)
python3 tools/gen_runtime_embed.py           # po zmianie source-code/compiler/runtime: odśwież osadzony runtime
```
Wymagane pakiety systemowe: `libzstd-dev`, `libsodium-dev`, `libsqlite3-dev`. Przy pracy nad runtime możesz wskazać katalog
źródłowy zmienną `HSHARP_RUNTIME_DIR=source-code/compiler/runtime`.

Obsługa archiwów `.hlib` nie jest zaimplementowana w tym repozytorium: `source-code/hlib` to cienki most (zob. jego `README.md`),
który przez `use "bit -> hlib"` (zależność `-> hlib => newest` w jego `Bit.hk`) wywołuje bibliotekę `hlib` z bit.io. Kompilator i `h# lib` wołają tylko ten most.

---

## Narzędzia

| Narzędzie | Opis | Backend |
|-----------|------|---------|
| `h#` | Kompilator + CLI | C++ (g++), statyczne binarki (musl), cross-compilation |
| `bit` | Menedżer projektów i bibliotek | — |

Interpretera nie ma: `h# run` kompiluje plik do tymczasowej binarki i od razu ją uruchamia.

### Komendy

```bash
# Kompilacja i uruchomienie
h# run src/main.h#

# Natywna binarka
h# compile src/main.h#
h# compile src/main.h# --release -o myapp
h# compile src/main.h# --target linux-aarch64

# --emit: kontrola rodzaju artefaktu
h# compile src/main.h#               # -> binarka (domyślnie)
h# compile src/main.h# --emit obj    # -> plik .o (obiekt)
h# compile src/main.h# --emit so     # -> biblioteka .so/.dylib
h# compile src/main.h# --emit lib    # -> archiwum statyczne .a

# Sprawdź składnię i typy
h# check src/main.h#
h# check a.h# b.h# c.h#

# Testy (#[test])
h# test tests/main_test.h#

# Nowy projekt (domyślnie edycja 2027)
h# new myapp
h# new myapp --template cybersec
h# new myapp --template web
h# new myapp --template tui
h# new myapp --template lib

# Edycje, cele, archiwa .hlib
h# editions
h# targets
h# lib build src/lib.h# -o lib.hlib --lib-version 1.0.0
```

### Testy

`h# test plik.h#` kompiluje plik i uruchamia każdą funkcję `#[test]`. Raport ma jedną linię na test
(`test nazwa ... ok`) i podsumowanie `test result: ok. N run; 0 failed; 0 skipped`. Testy bibliotek, które plik importuje,
są dołączane do raportu. Uwaga: `assert_eq` na napisach z różnych źródeł może porównywać adresy — dla napisów użyj
`assert_true(a == b)`.

---

## Składnia H#

```hsharp
;; Komentarz liniowy
/// Komentarz dokumentacyjny
// Komentarz blokowy \\

;; Import
use "std -> io"           from "io"
use "std -> crypto"       from "crypto"
use "std -> net_http"       from "http"    ;; klient (get/post/put/delete/request, nagłówki) + serwer (new_server, route, bind, serve) [2027]
use "std -> json"         from "json"
use "python -> numpy"     from "np"
use "github.com/u/repo"   from "repo"

;; Typy: int uint f64 f32 bool string bytes i8 i16 i32 i64 u8 u16 u32 u64

;; Zmienne
let x: int = 42
let mut counter: int = 0
let name: string = "HackerOS"

;; String interpolation (v0.8 — now with working {expr} markers)
let msg: string = "Hello, {name}! x = {x}"
write(msg)

;; Funkcja
fn add(a: int, b: int) -> int is
    return a + b
end

;; Skrócona forma
fn double(x: int) -> int = x * 2

;; Publiczna funkcja
pub fn greet(name: string) -> string is
    return "Hello, " + name + "!"
end

;; Async
async fn fetch(url: string) -> string is
    let resp = http::get(url)?
    return resp.body
end

;; Struct
struct Point is
    pub x: f64
    pub y: f64
end

impl Point is
    fn distance(self, other: Point) -> f64 is
        let dx = self.x - other.x
        let dy = self.y - other.y
        return math::sqrt(dx * dx + dy * dy)
    end
end

;; Enum
enum Status is
    Ok
    Error(string)
    Pending
end

;; Generics
fn first<T>(arr: [T]) -> T? is
    if arr.len() == 0 is
        return nil
    end
    return arr[0]
end

;; Traits
trait Printable is
    fn print(self)
end

impl Point : Printable is
    fn print(self) is
        write("(" + to_string(self.x) + ", " + to_string(self.y) + ")")
    end
end

;; Closures (także zwracane z funkcji; zmienne `let mut` przypisywane w closure są współdzielone)
let double = |x: int| -> int is x * 2 end
let sum = arr.iter().map(|x| x * 2).filter(|x| x > 4).collect()

;; Kontrola przepływu
if x > 10 is
    write("big")
elsif x > 5 is
    write("medium")
else is
    write("small")
end

for i in 0..=9 is
    write(to_string(i))
end

let mut i: int = 0
while i < 10 is
    i += 1
end

match status is
    Status::Ok          => write("ok")
    Status::Error(msg)  => write("error: " + msg)
    Status::Pending     => write("pending")
end

;; Operator ?
fn read_config(path: string) -> string? is
    let content = fs::read(path)?
    return content
end

;; FFI
extern static [c] is
    fn malloc(size: int) -> int
    fn free(ptr: int)
end

extern dynamic [c, "libssl"] is
    fn SSL_connect(fd: int) -> int
end

extern static [python, "numpy"] is
    fn array(data: string) -> any
    fn mean(arr: any) -> f64
end

;; Unsafe
unsafe arena(65536) is
    let raw: string = "raw data"
end

;; Moduły
mod utils is
    pub fn hex_encode(data: string) -> string is
        return conv::to_hex(data)
    end
end

;; Testy
#[test]
fn test_add() is
    assert_eq(add(2, 3), 5)
    assert_eq(add(-1, 1), 0)
end

#[test]
fn test_string_ops() is
    let s = "hello"
    assert_eq(s.len(), 5)
    assert_true(s.starts_with("hel"))
end
```

---

## Błędy wykonania i pamięć (edycja 2027)

Błąd wykonania ma klasę (`div`, `index`, `null`, `oom`, …) i politykę ustawianą w środowisku programu: `HSH_FAULTS=index=warn,*=panic`,
`HSH_PANIC=abort`, `HSH_PANIC_EXIT=70`, `HSH_PANIC_FORMAT=json`, `HSH_MEM_LIMIT=512M`, `HSH_MEM_DEBUG=1`. Segfault i stack overflow są zgłaszane słowami.
Pełna lista: [`docs/FAULTS.md`](docs/FAULTS.md). Model pamięci, to co działa i to co jest zaplanowane: [`docs/MEMORY.md`](docs/MEMORY.md).
Nowe moduły: `std -> secure`, `std -> slab`, `std -> cell`, `std -> faults`; `std -> mem` przestał być atrapą. Znane problemy: [`docs/KNOWN-ISSUES.md`](docs/KNOWN-ISSUES.md).


## Komentarze

| zapis | znaczenie |
|---|---|
| `;; tekst` | komentarz jednolinijkowy |
| `/// tekst` | komentarz dokumentacyjny — kolejne linie `///` tworzą jeden blok opisujący następny element (funkcję, `struct`, pole, wariant `enum`); LSP pokazuje go w podpowiedzi, a narzędzia czytają go z `Module::doc_comments`. `////` to zwykły komentarz |
| `// treść \\` | komentarz wielolinijkowy — wszystko do zamykającego `\\` jest ignorowane (także `fn`, `end`, napisy i nowe linie); może stać też w środku linii. Niezamknięty daje błąd wskazujący otwierające `//` |

`h# fmt` nie rusza wnętrza komentarza wielolinijkowego. To nie jest nowa edycja — działa w `using "2026"`. Przykład: [`examples/comments.h#`](examples/comments.h#).

---

## Edycje (`using`)

**Edycja** to nazwana migawka składni i reguł języka, wybierana **osobno dla każdego pliku**:

```hsharp
using: 2027

fn main() is
    defer writeln("koniec")
    writeln("Hello from H# 2027")
end
```

Istnieją dwie edycje: **2026** (domyślna) i **2027**.

| Obszar | 2026 | 2027 |
|--------|------|------|
| Wypisywanie z nową linią | `println(x)` (i `write(x)`) | `writeln(x)` (`println` jest błędem) |
| Wypisywanie bez nowej linii | `print(x)` | `write(x)` (i `print(x)`) — **`write` przestaje dopisywać nową linię** |
| Wypisywanie na stderr | — | `ewrite(x)` |
| Sprzątanie zasobów | ręczne zwalnianie przy każdym `return` | `defer` (wykonuje się przy wyjściu z bloku, w odwrotnej kolejności) |
| Zwracanie błędów | struktury z polem błędu | krotki `(T, err)` (`err` to alias `string`, `""` = brak błędu) i operator `?` |
| Sprzątanie tylko przy błędzie | ręczne `if` przy każdym `return` | `errdefer` |
| Współbieżność | `async fn` | `std -> conc`: grupy zadań, kanały, `select`, timeouty, anulowanie |
| https | — | `https://` w kliencie HTTP (OpenSSL ładowany w czasie działania, weryfikacja domyślnie) |
| Operacje systemowe | `proc::shell` (proces `sh`) | `use "std -> posix"`: natywne `kill`, `open` z `O_EXCL`, `flock`, `lock_file` |

Nowe konstrukcje w starszym pliku, i nazwy usunięte w nowszej edycji, są błędem kompilacji z informacją o edycji:

```
error: the `defer` statement was introduced in edition "2027" and is not available in edition "2026"
  help: write `using: 2027` (or newer) at the top of the file, or pass `--edition 2027` ...
error: `println` is not available in edition "2027" — edition "2027" replaced it with `writeln`
  help: use `writeln` instead, or declare `using "2026"` at the top of the file to keep the old name
```

- **Brak `using` = edycja 2026**, nie najnowsza — stary kod kompiluje się bez zmian po aktualizacji kompilatora.
  Nowe projekty z `h# new` startują w 2027.
- **Każdy plik żyje we własnej edycji**: `main.h#`, pliki `mod`, biblioteki `bit` / `hlib` / `workspace` mogą
  być napisane w starszej lub nowszej edycji niż plik, który je importuje. Edycje nigdy nie przeciekają.
- Nieznana edycja (np. `using "2099"`) to twardy błąd z podpowiedzią;
  `using` musi być jedno, przed pierwszym elementem (`fn`/`struct`/…).
- Domyślna edycja dla plików bez `using` (od najwyższego priorytetu):
  `--edition <rok>` → `HSHARP_EDITION=<rok>` → `Bit.hk` `[edition]` → 2026.
- Biblioteka z własnym `Bit.hk` używa **własnego** `[edition]`; `std` ma edycję pliku (moduły `posix` i `net_http` są w 2027);
  `.hlib` zapisuje edycję w manifeście (`h# lib inspect`).
- Własna funkcja o nazwie `println`/`ewrite`/`err` w Twoim pliku nie jest mylona z wbudowaną.
- `writeln` i `ewrite` istnieją od 2027: w pliku 2026 `writeln` jest błędem (wcześniej działało jako nieudokumentowany alias).

### Operator `?`, `errdefer`, `h# fix`

```hsharp
using: 2027

fn calc(a: int, b: int) -> (int, err) is
    let x = div(a, b)?          ;; błąd => return (0, <błąd>)
    check(x)?                   ;; funkcja zwracająca err: instrukcja bez wartości
    return (x * 2, "")
end

fn write_atomic(path: string, data: string) -> err is
    let tmp = path + ".tmp"
    errdefer posix::unlink(tmp)  ;; tylko gdy funkcja zwróci błąd
    ...
end
```

`?` działa w funkcji zwracającej `(T, err)` lub `err` (jako inicjalizator `let` albo samodzielna instrukcja); pierwsza część wyniku
dostaje wartość zerową dla `int`/`f64`/`bool`/`string`/`err`. `errdefer` wymaga takiej funkcji i nie działa w closure.

Migracja istniejącego kodu: **`h# fix --edition 2027`** przepisuje `println(`→`writeln(`, `write(`→`writeln(` (żeby wynik programu
został ten sam — w 2027 `write` nie dopisuje nowej linii), `proc::shell("kill -9 " + …)`→`posix::kill(…, posix::SIGKILL)`, ustawia
`using: 2027` i `[edition]` w `Bit.hk`. Działa na tokenach (nie rusza napisów, komentarzy ani Twoich funkcji o tych nazwach),
jest idempotentne; `--dry-run` pokazuje zmiany, `--check` zwraca kod 1, gdy coś by się zmieniło.

Dodatkowe reguły `h# fix --edition 2027` (zachowują wynik programu):

- `eprint(` / `eprintln(` → `ewrite(`.
- `tab.get(i)` na tablicy skalarów (`[int]`, `[string]`, `[bool]`, `[f64]`, ...) zadeklarowanej w tym samym pliku: w 2027 `get` zwraca `T?`
  (nil poza zakresem), w 2026 dawało wartość zerową, więc dostaje `.unwrap_or(<zero>)`. Pozostałe `.get(..)` (tablica struktur, mapa, pole)
  trafiają na listę `review:` do decyzji człowieka.
- Błędy wykonania (indeks poza tablicą, dzielenie przez zero, null, nieudany `assert`) w 2027 to panika (kod wyjścia 101), a w 2026 ostrzeżenie
  i wartość zerowa. Tego nie da się przepisać automatycznie: `h# fix` zlicza `tab[i]` z wyliczanym indeksem i przypomina o
  `get [std::recover] from [*]` / `recover::run(|| is ... end)?`, który zamienia panikę w wartość `err`.

```bash
h# fix --edition 2027 --dry-run
h# fix --edition 2027
h# editions                          # lista edycji + skąd pochodzi domyślna
h# run main.h# --edition 2027        # flaga działa przy każdej komendzie (compile, check, run, lib build)
h# compile main.h# --verbose         # pokazuje edycję każdego pliku; ostrzega, gdy build miesza edycje
```

W `Bit.hk` (sekcja tylko dla `lang => h#`, dla `hl`/`hs` ignorowana z ostrzeżeniem):

```
[edition]
-> edition   => 2027     ;; domyślna edycja plików bez `using`

[package]
-> toolchain => 1.0      ;; minimalna wersja H#: `h# --version` ≥ 1.0, starsza = błąd
```

Przykłady: [`examples/editions/`](examples/editions/README.md).

---

## Featury i kompilacja warunkowa

Featury wybiera się **przy starcie kompilatora** — nic nie przepisuje źródeł (żadnego `sed`, żadnego generowanego pliku).
Kod wyłączonego featura jest parsowany, ale nie jest sprawdzany typami, nie jest generowany i nie trafia do binarki.

```bash
h# compile src/main.h# --features fast,simd     # flaga globalna, działa przy compile/check/run/test/lib build…
h# compile src/main.h# -F fast -F simd          # -F, powtarzalna; przecinki i spacje są równoważne
HSHARP_FEATURES=fast h# check src/main.h#       # to samo przez środowisko (flaga ma pierwszeństwo)
h# run --features fast main.h#                  # UWAGA: przy `run` flaga musi stać PRZED plikiem (po nim to argumenty programu)
```

W kodzie:

```
#[cfg(feature = "fast")]
fn fast_path() is ... end

#[cfg(not(feature = "fast"))]
fn fast_path() is ... end

#[cfg(all(feature = "a", feature = "b"))]    ;; all(..) / any(..) / not(..) / true / false

struct Conn is
    host: string
    #[cfg(feature = "tls")]
    cert: string                              ;; pole struktury
end

fn main() is
    #[cfg(feature = "tls")]
    write("tls")                              ;; instrukcja
    if feature_enabled("fast") is ... end     ;; literał bool, ustalany podczas parsowania
    let all: [string] = enabled_features()    ;; literał tablicy z włączonymi featurami
end
```

`#[cfg(...)]` działa na: itemach (`fn`, `struct`, `enum`, `trait`, `impl`, `type`, `const`, `extern`, `mod`), członkach
`impl`/`trait`, polach struktur, wariantach `enum`, importach `use` i instrukcjach. Kilka `#[cfg]` na jednym elemencie
muszą zachodzić wszystkie. Literówka w predykacie (`#[cfg(banan)]`) to błąd z podpowiedzią. Nazwy featurów: litery, cyfry, `-`, `_`.
Własna `fn feature_enabled` / `fn enabled_features` w pliku ma pierwszeństwo przed wbudowaną.

Menedżer `bit` robi to za Ciebie: `bit build --features fast` rozwija sekcję `[features]` z `Bit.hk` i uruchamia `h#`
z gotową listą (patrz README bita). Testy: `tests/parser/conditional_test.h#`.

---

## Standard Library (87 modułów)

```hsharp
use "std -> io"             from "io"      ;; read_line, write
use "std -> sec"            from "sec"     ;; xor, scan_port, rot13
use "std -> crypto"         from "crypto"  ;; sha256, aes, random_bytes
use "std -> crypto_aes"     from "aes"     ;; encrypt, decrypt, GCM
use "std -> crypto_rsa"     from "rsa"     ;; generate, encrypt, sign
use "std -> json"           from "json"    ;; parse, stringify, get, set
use "std -> math"           from "math"    ;; sin, cos, sqrt, PI
use "std -> math_ext"       from "mx"      ;; mean, median, std_dev
use "std -> strings"        from "str"     ;; trim, split, join, replace
use "std -> fs"             from "fs"      ;; read, write, mkdir, exists
use "std -> path"           from "path"    ;; join, parent, stem, ext
use "std -> net_tcp"        from "tcp"     ;; connect, listen, accept, accept_timeout, try_recv, send, set_timeout
use "std -> net_udp"        from "udp"     ;; bind, send_to, recv_from
use "std -> net_http"       from "http"    ;; klient (get/post/put/delete/request, nagłówki) + serwer (new_server, route, bind, serve) [2027]
use "std -> net_dns"        from "dns"     ;; resolve, resolve_all, reverse_lookup, mx, txt, ns, cname, query_server (protokół DNS po UDP)
use "std -> net_ssh"        from "ssh"     ;; connect, exec_ssh, sftp
use "std -> net_ip"         from "ip"      ;; is_ipv4/is_ipv6 (inet_pton), normalize_ipv6, is_private, cidr_match, public_ip
use "std -> os"             from "os"      ;; platform, hostname, username
use "std -> env"            from "env"     ;; get, set, args, home
use "std -> sys"            from "sys"     ;; cpu_count, memory_total, uptime
use "std -> time"           from "t"       ;; now_unix, sleep_ms, format_time
use "std -> process"        from "proc"    ;; run, shell, spawn, kill
use "std -> signal"         from "sig"     ;; on_sigint, on_sigterm, raise
use "std -> log"            from "log"     ;; debug, info, warn, error
use "std -> fmt"            from "fmt"     ;; format, red, bold, green, table
use "std -> conv"           from "conv"    ;; str_to_int, int_to_hex, to_bytes
use "std -> buf"            from "buf"     ;; Buffer, write_buf, flush
use "std -> regex"          from "re"      ;; is_match, find, replace, split
use "std -> collections"    from "col"     ;; HashMap, HashSet, Queue, Stack
use "std -> sort"           from "sort"    ;; sort_ints, sort_by, binary_search
use "std -> iter"           from "iter"    ;; map, filter, reduce, zip, chain
use "std -> hash"           from "hash"    ;; fnv1a, fnv1a_64, murmur3, xxh32, crc32
use "std -> mem"            from "mem"     ;; alloc, free_ptr, copy_mem
use "std -> sync"           from "sync"    ;; Mutex, RwLock, Channel, atomic
use "std -> async_"         from "async"   ;; spawn, await, select, timeout
use "std -> channel"        from "chan"    ;; unbounded, bounded, select
use "std -> io_file"        from "iof"     ;; open_read, write_fd, seek
use "std -> encoding_base64" from "b64"   ;; encode, decode
use "std -> encoding_url"   from "url"     ;; encode, decode, parse_query
use "std -> csv"            from "csv"     ;; parse, stringify, get_row
use "std -> yaml"           from "yaml"    ;; parse, stringify, get
use "std -> toml"           from "toml"    ;; parse, get, get_int, get_bool
use "std -> xml"            from "xml"     ;; parse, get_attr, get_text
use "std -> json"           from "json"    ;; parse, stringify, get, query
use "std -> db"             from "db"      ;; sqlite_open, pg_connect, query
use "std -> sqlite"         from "sqlite"  ;; open, exec, query, close
use "std -> postgres"       from "pg"      ;; connect, query, transaction
use "std -> redis"          from "redis"   ;; connect, get, set, expire
use "std -> uuid"           from "uuid"    ;; v4, v5 (SHA-1, deterministyczne), is_valid
use "std -> config"         from "cfg"     ;; load, get, get_int, get_bool
use "std -> cli"            from "cli"     ;; ArgParser, Flag, prompt
use "std -> term"           from "term"    ;; width, height, read_key, clear
use "std -> test"           from "test"    ;; assert_eq, assert_true, assert_err
use "std -> archive"        from "arc"     ;; tar_create, zip_extract, gz
use "std -> container"      from "ctr"     ;; pull, run, exec_container, stop
use "std -> cron"           from "cron"    ;; new_job, run_job, parse_expr
use "std -> gtk"            from "gtk"     ;; GTK4 GUI (HackerOS)
use "std -> http"           from "http"    ;; klient HTTP/1.1 i https: request, get/post/put/delete (+ _full), nagłówki, chunked, przekierowania, tls_ca/tls_insecure
use "std -> websocket"      from "ws"      ;; connect, send, on_message
use "std -> grpc"           from "grpc"    ;; channel, call, stream
use "std -> graphql"        from "gql"     ;; query, mutation, subscribe
use "std -> jwt"            from "jwt"     ;; sign, verify, decode
use "std -> smtp"           from "smtp"    ;; connect, send_mail, auth
use "std -> pubsub"         from "pubsub"  ;; publish, subscribe, channel
use "std -> rate_limit"     from "rl"      ;; new, check, reset
use "std -> cache"          from "cache"   ;; get, set, ttl, invalidate
use "std -> image"          from "img"     ;; load, resize, save, convert
use "std -> audio"          from "audio"   ;; load, to_wav, play/stop (paplay/aplay/afplay/ffplay), try_to_mp3 (lame/ffmpeg)
use "std -> pdf_gen"        from "pdf"     ;; create, add_page, add_text
use "std -> template"       from "tpl"     ;; render, compile, from_file
use "std -> diff"           from "diff"    ;; diff_lines, diff_chars, patch, patch_checked
use "std -> money"          from "money"   ;; parse, add, format, convert
use "std -> msgpack"        from "mp"      ;; encode, decode
use "std -> protobuf"       from "proto"   ;; encode, decode, from_schema
use "std -> tls"            from "tls"     ;; wrap, handshake, load_cert
use "std -> mime"           from "mime"    ;; from_ext, from_bytes, is_text
use "std -> hk"             from "hk"      ;; HackerOS kernel interface
use "std -> sec"            from "sec"     ;; xor, rot13, scan_port, shellcode
use "std -> color"          from "color"   ;; rgb, hex, ansi, gradient
use "std -> date"           from "date"    ;; parse, format, diff, add_days
use "std -> hex"            from "hex"     ;; encode, decode, dump
use "std -> base64"         from "b64"     ;; encode, decode, url_safe
use "std -> tar_gen"        from "tar"     ;; create, add_file, extract
use "std -> zip_gen"        from "zip"     ;; create, add_file, extract
use "std -> net_ip"         from "ip"      ;; parse, is_private, subnet_of
use "std -> sort"           from "sort"    ;; quicksort, mergesort, search
use "std -> iter"           from "iter"    ;; map, filter, zip, fold, take
use "std -> hk"             from "hk"      ;; HackerOS — syscalls, HAL
```

---

## Przykłady

```
examples/
  hello-world.h#    Hello World
  showcase.h#       Prezentacja języka
  more/
    cli_tool.h#     CLI narzędzie
    port_scanner.h# Port scanner (cybersec)
    scanner.h#      Network scanner
    xor_cipher.h#   XOR encrypt/decrypt
    json_example.h# JSON parsing
    http_server.h#  HTTP server
    gui_hello.h#    GTK4 Hello (HackerOS)
    python_interop.h# Python libs bridge
```

---

## Testy

H# wspiera wbudowany system testów. Uruchamianie testów:

```bash
h# check tests/            # weryfikacja składni i typów
```

Pisanie testów:

```hsharp
use "std -> test" from "test"
use "std -> posix"          from "posix"   ;; kill, open (O_EXCL), read, write, flock, lock_file  [tylko edycja 2027]
use "std -> conc"           from "conc"    ;; group/spawn/join_timeout/cancel, chan/send/recv, select, scope, with_timeout  [edycja 2027]
use "std -> num"            from "num"     ;; wrapping_*, checked_* -> (int, string), u32: add_u32, rotl32, ...

#[test]
fn test_arithmetic() is
    assert_eq(2 + 2, 4)
    assert_eq(10 / 2, 5)
    assert_true(3 > 2)
end

#[test]
fn test_strings() is
    let s = "hello"
    assert_eq(s.len(), 5)
    assert_true(s.contains("ell"))
end

#[test]
fn test_error_handling() is
    let result = fs::read("/nonexistent")?
    assert_err(result)
end
```

---

## Licencja

MPL 2.0 — HackerOS Team

## Edition 2027: C interop without shim files

`extern` blocks can `include` headers, import constants and structs, contain C bodies (`fn f(x: i32) -> i32 = "..."`), pass H# closures to C as callbacks, and `#[export_c]` functions back. Also `#[init]`, `#[atfork]`, `#[inline]` across modules, `#[cfg(os/arch/...)]`, statics with any initialiser, `std::atomic`, `std::cffi`. See [docs/edition-2027-c-interop.md](docs/edition-2027-c-interop.md) and `examples/c-interop`.

## Edition 2027: aliasing, `#[copy]`, fewer leaks

Warning M010 for `let mut x = param` + write through `x`; `copy(x)` and `#[copy]` structs; block-local structs that never escape are released automatically; `h# test --leaks`, `--deny-leaks`, `h# run --leaks`; `std::leaks`. See [docs/edition-2027-memory.md](docs/edition-2027-memory.md).
