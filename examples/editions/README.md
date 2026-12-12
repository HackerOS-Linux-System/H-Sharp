# Editions

An **edition** is the version of H#'s syntax and names a file is written in, chosen per file with `using: <year>`.

| File | Edition | Shows |
|------|---------|-------|
| [`hello-2026.h#`](hello-2026.h#) | 2026 | `println` (the baseline) |
| [`hello-2027.h#`](hello-2027.h#) | 2027 | `writeln`, `ewrite`, `defer`, `(T, err)` |
| [`lock-2027.h#`](lock-2027.h#) | 2027 | `std::posix` lock file + `defer` |
| [`imports-2027.h#`](imports-2027.h#) | 2027 | every form of `get [...] from [...]` |
| [`memory-2027.h#`](memory-2027.h#) | 2027 | string lowering, `Drop`, `std::arenas`, `std::strview`, `--mem-stats` |

```bash
h# run examples/editions/hello-2026.h#
h# run examples/editions/hello-2027.h#
h# editions                                   # which editions exist and which one applies
```

Mixing them up is a compile error that names the edition: `println` in a 2027 file, or `defer` / `std::posix` / `writeln`
in a 2026 file. A file without `using` is read as 2026 (so code written before 2027 keeps compiling) unless
`--edition`, `HSHARP_EDITION` or `Bit.hk` `[edition]` say otherwise.
