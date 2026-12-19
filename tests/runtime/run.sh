#!/bin/bash
# Runtime behaviour tests: every file in cases/ starts with a `;; EXPECT ...` line:
#   exit=<code>  stdout="<text, \n allowed>"  stderr="<substring>"  env=NAME=value
#   needs=compiler   the case exercises a change in the compiler sources: skipped unless HSH_TEST_NEW_COMPILER=1 (use it with an h# built from this tree)
# usage: tests/runtime/run.sh [h# binary]      (HSHARP_RUNTIME_DIR picks the runtime under test)
H=${1:-h#}
DIR=$(cd "$(dirname "$0")" && pwd)
TMP=$(mktemp -d)
fail=0; n=0
for f in "$DIR"/cases/*.h#; do
  name=$(basename "$f" .h#)
  exp=$(grep -m1 '^;; EXPECT' "$f")
  want_exit=$(printf '%s' "$exp" | sed -n 's/.*exit=\([0-9]*\).*/\1/p')
  want_out=$(printf '%s' "$exp" | sed -n 's/.*stdout="\([^"]*\)".*/\1/p')
  want_err=$(printf '%s' "$exp" | sed -n 's/.*stderr="\([^"]*\)".*/\1/p')
  want_env=$(printf '%s' "$exp" | sed -n 's/.*env=\([A-Za-z_]*=[^ ]*\).*/\1/p')
  case "$exp" in *needs=compiler*) if [ "$HSH_TEST_NEW_COMPILER" != 1 ]; then echo "skip $name: needs a compiler built from this tree (set HSH_TEST_NEW_COMPILER=1)"; continue; fi;; esac
  if [ -z "$exp" ]; then echo "skip $name: no ;; EXPECT line"; continue; fi
  n=$((n+1))
  if ! "$H" compile "$f" -o "$TMP/$name" >"$TMP/$name.build" 2>&1; then echo "FAIL $name: does not compile"; sed 's/\x1b\[[0-9;]*m//g' "$TMP/$name.build" | head -5; fail=$((fail+1)); continue; fi
  if [ -n "$want_env" ]; then env "$want_env" "$TMP/$name" >"$TMP/$name.out" 2>"$TMP/$name.err"; else "$TMP/$name" >"$TMP/$name.out" 2>"$TMP/$name.err"; fi
  rc=$?
  ok=1
  [ "$rc" = "$want_exit" ] || { echo "FAIL $name: exit $rc, want $want_exit"; ok=0; }
  if [ -n "$want_out" ]; then printf '%b\n' "$want_out" >"$TMP/$name.want"; diff -q "$TMP/$name.want" "$TMP/$name.out" >/dev/null 2>&1 || { echo "FAIL $name: stdout differs"; diff "$TMP/$name.want" "$TMP/$name.out" | head -4; ok=0; }; fi
  if [ -n "$want_err" ]; then grep -qF "$want_err" "$TMP/$name.err" || { echo "FAIL $name: stderr lacks \"$want_err\""; ok=0; }; fi
  [ $ok = 1 ] && echo "ok   $name" || fail=$((fail+1))
done
rm -rf "$TMP"
echo "$((n-fail))/$n runtime tests passed"
[ $fail = 0 ]
