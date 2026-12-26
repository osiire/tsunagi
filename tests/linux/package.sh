#!/bin/sh
# Uses the packages as others would, from git: `tsunagi` alone in one project, and `tsunagi-http` and `tsunagi-postgres` in others. Needs cc and git. Needs curl. Ports 18208 and 18209 must be free.
cd "$(dirname "$0")/../.." || exit 1
root=$PWD; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; bad=0
export PATH="$root/.toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux/bin:$PATH" LEAN_NUM_THREADS=3
low="nice -n 19 ionice -c3"
check() { if [ "$2" = 0 ]; then echo "ok   $1"; else echo "FAIL $1"; [ -z "$3" ] || cat "$3"; bad=1; fi; }
# What git would publish now, also what is not committed yet.
mkdir "$d/pub" "$d/user"
git ls-files -co --exclude-standard | while read -r f; do [ ! -f "$f" ] || echo "$f"; done | tar -c -T - | tar -x -C "$d/pub"
(cd "$d/pub" && git init -q && git add -A && git -c user.name=t -c user.email=t@example.invalid commit -qm t && git tag v0.1.0) || exit 1
cp tests/linux/user/Main.lean lean-toolchain "$d/user"; cd "$d/user" || exit 1
printf 'name = "user"\ndefaultTargets = ["user"]\n[[require]]\nname = "tsunagi"\ngit = "file://%s"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "user"\nroot = "Main"\n' "$d/pub" > lakefile.toml
$low lake build > log 2>&1; check "builds from git" $? log
grep -q "warning\|sorry" log; [ $? = 1 ]; check "without warnings" $? log
[ "$(.lake/build/bin/user; .lake/build/bin/user | head -n 1)" = "6 bytes
port 18208 is free: true
outside: error 18
12 bytes" ]; check "runs" $?
wrong() { # NAME SED WORDS: this change of the example must not go through, and the message must have WORDS
  sed "$2" Main.lean > Wrong.lean; cmp -s Main.lean Wrong.lean && { check "$1: nothing changed" 1; return; }
  $low lake env lean Wrong.lean > "$1.log" 2>&1; [ $? = 1 ] && grep -q "$3" "$1.log"; check "refused: $1" $? "$1.log"
}
wrong "forget to close" '/let _ ← (Call.close fd).ask/d' "unsolved goals\|simp"
wrong "close twice" 's/^\( *\)let _ ← (Call.close fd).ask/&\n&/' "unsolved goals\|simp"
wrong "bind after close" 's/^    let bound ← .*/    let _ ← (Call.close fd).ask\n&/' "unsolved goals\|simp"
wrong "no proof" 's/⟨portFree port, portFree_safe port⟩/portFree port/' "Checked Bool"
awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/Tsunagi/Linux/README.md" > Readme.lean
[ -s Readme.lean ] && $low lake env lean Readme.lean > readme.log 2>&1; check "the example of the guide" $? readme.log
awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/Tsunagi/README.md" > Hello.lean
mkdir "$d/web"; mv Hello.lean "$d/web"; cp lean-toolchain "$d/web"; cd "$d/web" || exit 1
printf 'name = "web"\n[[require]]\nname = "tsunagi-http"\ngit = "file://%s"\nsubDir = "http"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "hello"\nroot = "Hello"\n' "$d/pub" > lakefile.toml
$low lake build hello > hello.log 2>&1; check "a server from the guide" $? hello.log
.lake/build/bin/hello & p=$!; sleep .5; curl -s -m 5 http://127.0.0.1:18209/ > a; curl -s -m 5 http://127.0.0.1:18209/ >> a; kill $p
[ "$(cat a)" = "hello, number 1
hello, number 2" ]; check "it answers" $? a
# OpenSSL and a solver are in every program of Lean since 4.37: its runtime names them. The compiler must not be.
[ "$(stat -c %s .lake/build/bin/hello)" -lt 14000000 ]; check "without Lean in it" $?
mkdir "$d/data"; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/postgres/README.md" > "$d/data/Guest.lean"; cp lean-toolchain "$d/data"; cd "$d/data" || exit 1
printf 'name = "data"\n[[require]]\nname = "tsunagi-postgres"\ngit = "file://%s"\nsubDir = "postgres"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "guest"\nroot = "Guest"\n' "$d/pub" > lakefile.toml
$low lake build guest > guest.log 2>&1; check "the example for PostgreSQL" $? guest.log
[ "$(env -u PGPASSWORD .lake/build/bin/guest 2>&1)" = "PGPASSWORD is not set" ]; check "it runs" $?
[ $bad = 0 ] && echo pass; exit $bad
