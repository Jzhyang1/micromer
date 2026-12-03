#!/bin/sh
# Usage: tests/run.sh path/to/micromer
# Programs in examples/ must check and run; each file in examples/errors/ must be
# rejected with the message on its `// expect:` line. If a C compiler is available, the
# --emit-c output of each program in examples/ must compile and behave the same (files
# containing "no-c-run" are only compiled). Programs with per-environment bodies are compiled
# for the host (its architecture's body, e.g. its `asm`), and run from a -DMMR_SIM build,
# which picks the bodies the interpreter runs. Included files live in subdirectories.
bin=${1:?usage: tests/run.sh path/to/micromer}
root=$(cd "$(dirname "$0")/.." && pwd)
fail=0
for f in "$root"/examples/*.mmr; do
    if ! "$bin" "$f" >/dev/null 2>&1; then echo "FAIL (should pass): $f"; "$bin" "$f" 2>&1 | sed 's/^/    /'; fail=1; fi
done
for f in "$root"/examples/errors/*.mmr; do
    want=$(sed -n 's|^// expect: ||p' "$f" | head -1)
    out=$("$bin" "$f" 2>&1) && { echo "FAIL (should be rejected): $f"; fail=1; continue; }
    case "$out" in
        *"$want"*) ;;
        *) echo "FAIL: $f"; echo "    want: $want"; echo "$out" | sed 's/^/    got:  /'; fail=1 ;;
    esac
done
if command -v cc >/dev/null 2>&1; then
    tmp=$(mktemp -d)
    for f in "$root"/examples/*.mmr; do
        n=$(basename "$f" .mmr)
        cflags="-std=c99 -Wall -Werror -Wno-unused -Wno-missing-braces"
        if ! "$bin" --emit-c "$f" >"$tmp/$n.c" || ! cc $cflags -o "$tmp/$n" "$tmp/$n.c" 2>"$tmp/err"; then
            echo "FAIL (C output doesn't compile): $f"; sed 's/^/    /' "$tmp/err"; fail=1; continue
        fi
        grep -q "no-c-run" "$f" && continue # e.g. writes to device addresses: compile only
        if grep -q "MMR_SIM" "$tmp/$n.c" && ! cc $cflags -DMMR_SIM -o "$tmp/$n" "$tmp/$n.c" 2>"$tmp/err"; then
            echo "FAIL (C output doesn't compile with -DMMR_SIM): $f"; sed 's/^/    /' "$tmp/err"; fail=1; continue
        fi
        want=$("$bin" "$f"; echo "exit $?"); got=$("$tmp/$n"; echo "exit $?")
        [ "$want" = "$got" ] || { echo "FAIL (C output behaves differently): $f"; fail=1; }
    done
    rm -rf "$tmp"
else
    echo "(no cc: skipped the --emit-c checks)"
fi
[ $fail = 0 ] && echo "all tests passed"
exit $fail
