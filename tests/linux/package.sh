#!/bin/sh
# Uses the packages as others would, from git: `tsunagi` alone in one project, and `tsunagi-http`, `tsunagi-postgres`, `tsunagi-grpc`, `tsunagi-oidc`, `tsunagi-pdf`, `tsunagi-rabbitmq-postgres` and `tsunagi-redis` in others. Needs cc and git. Needs curl. Ports 18208, 18209 and 18205 must be free. The projects do not need each other, so they are built two at a time; more would slow down the other tests.
cd "$(dirname "$0")/../.." || exit 1
root=$PWD; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
export PATH="$root/.toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux/bin:$PATH" LEAN_NUM_THREADS=2
low="nice -n 19 ionice -c3"
check() { if [ "$2" = 0 ]; then echo "ok   $1"; else echo "FAIL $1"; [ -z "$3" ] || cat "$3"; touch "$d/bad"; fi; }
# What git would publish now, also what is not committed yet.
mkdir "$d/pub" "$d/user"
git ls-files -co --exclude-standard | while read -r f; do [ ! -f "$f" ] || echo "$f"; done | tar -c -T - | tar -x -C "$d/pub"
(cd "$d/pub" && git init -q && git add -A && git -c user.name=t -c user.email=t@example.invalid commit -qm t && git tag v0.1.0) || exit 1
alone() (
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
)
web() (
mkdir "$d/web"; awk '/^```lean/{f=1;next} /^```/{if (f) exit} f' "$root/Tsunagi/README.md" > "$d/web/Hello.lean"; cp lean-toolchain "$d/web"; cd "$d/web" || exit 1
printf 'name = "web"\n[[require]]\nname = "tsunagi-http"\ngit = "file://%s"\nsubDir = "http"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "hello"\nroot = "Hello"\n' "$d/pub" > lakefile.toml
$low lake build hello > hello.log 2>&1; check "a server from the guide" $? hello.log
.lake/build/bin/hello & p=$!; sleep .5; curl -s -m 5 http://127.0.0.1:18209/ > a; curl -s -m 5 http://127.0.0.1:18209/ >> a; kill $p
[ "$(cat a)" = "hello, number 1
hello, number 2" ]; check "it answers" $? a
# OpenSSL and a solver are in every program of Lean since 4.37: its runtime names them. The compiler must not be.
[ "$(stat -c %s .lake/build/bin/hello)" -lt 14000000 ]; check "without Lean in it" $?
# The same program both ways, with the files that the guide shows. Each begins with its name.
sed 's/^tsu main$/tsu without main\n&/' Hello.lean > App.lean
awk '/^```/{f="";next} /^-- (Main|Released|Once)\.lean:/{f=substr($2, 1, length($2) - 1)} f {print > f}' "$root/Tsunagi/README.md"
printf '[[lean_lib]]\nname = "parts"\nroots = ["App", "Once"]\n[[lean_exe]]\nname = "daily"\nroot = "Main"\n[[lean_exe]]\nname = "released"\nroot = "Released"\n' >> lakefile.toml
$low lake build daily released > both.log 2>&1; check "both ways from the guide" $? both.log
for x in daily released; do
.lake/build/bin/$x & p=$!; sleep .5; curl -s -m 5 http://127.0.0.1:18209/ > a; curl -s -m 5 http://127.0.0.1:18209/ >> a; kill $p
[ "$(cat a)" = "hello, number 1
hello, number 2" ]; check "it answers: $x" $? a
done
)
data() (
mkdir "$d/data"; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/postgres/README.md" > "$d/data/Guest.lean"; cp lean-toolchain "$d/data"; cd "$d/data" || exit 1
printf 'name = "data"\n[[require]]\nname = "tsunagi-postgres"\ngit = "file://%s"\nsubDir = "postgres"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "guest"\nroot = "Guest"\n' "$d/pub" > lakefile.toml
$low lake build guest > guest.log 2>&1; check "the example for PostgreSQL" $? guest.log
[ "$(env -u PGPASSWORD .lake/build/bin/guest 2>&1)" = "PGPASSWORD is not set" ]; check "it runs" $?
)
login() (
mkdir "$d/login"; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/oidc/README.md" > "$d/login/Door.lean"; cp lean-toolchain "$d/login"; cd "$d/login" || exit 1
printf 'name = "login"\n[[require]]\nname = "tsunagi-oidc"\ngit = "file://%s"\nsubDir = "oidc"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "door"\nroot = "Door"\n' "$d/pub" > lakefile.toml
$low lake build door > door.log 2>&1; check "the example for the login" $? door.log
.lake/build/bin/door > out 2>&1; [ $? = 2 ] && grep -q "login.tenant" out; check "it wants its settings" $? out
)
paper() (
mkdir "$d/paper"; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/pdf/README.md" > "$d/paper/List.lean"; cp lean-toolchain "$d/paper"; cd "$d/paper" || exit 1
printf 'name = "paper"\n[[require]]\nname = "tsunagi-pdf"\ngit = "file://%s"\nsubDir = "pdf"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "list"\nroot = "List"\n' "$d/pub" > lakefile.toml
$low lake build list > list.log 2>&1; check "the example for PDF" $? list.log
.lake/build/bin/list lakefile.toml list.pdf > out 2>&1; [ $? = 1 ] && grep -q "not a TrueType font" out; check "it wants a font" $? out
)
orders() (
mkdir "$d/orders"; cp "$root/programs/Stock/Main.lean" "$d/orders/Stock.lean"; cp lean-toolchain "$d/orders"; cd "$d/orders" || exit 1
printf 'name = "orders"\n[[require]]\nname = "tsunagi-rabbitmq-postgres"\ngit = "file://%s"\nsubDir = "rabbitmq-postgres"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "stock"\nroot = "Stock"\n' "$d/pub" > lakefile.toml
# In the same project, so that Tsunagi is not built once more.
awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/redis/README.md" > News.lean
printf '[[require]]\nname = "tsunagi-redis"\ngit = "file://%s"\nsubDir = "redis"\nrev = "v0.1.0"\n[[lean_exe]]\nname = "news"\nroot = "News"\n' "$d/pub" >> lakefile.toml
$low lake build stock > stock.log 2>&1; check "the example for RabbitMQ and PostgreSQL" $? stock.log
.lake/build/bin/stock > out 2>&1; [ $? = 2 ] && grep -q "RABBITMQ_PORT" out; check "it wants its settings" $? out
$low lake build news > news.log 2>&1; check "the example for Redis" $? news.log
env -u REDIS_PASSWORD .lake/build/bin/news > out 2>&1; [ $? = 2 ] && grep -q "REDIS_PASSWORD" out; check "it wants its password" $? out
)
calls() (
mkdir "$d/calls" "$d/calls/Talk"; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$root/grpc/README.md" | sed 's/18209/18205/' > "$d/calls/Hello.lean"; cp lean-toolchain "$d/calls"; cd "$d/calls" || exit 1
printf 'name = "calls"\n[[require]]\nname = "tsunagi-grpc"\ngit = "file://%s"\nsubDir = "grpc"\nrev = "v0.1.0"\n[[lean_lib]]\nname = "Talk"\n[[lean_exe]]\nname = "hello"\nroot = "Hello"\n' "$d/pub" > lakefile.toml
$low lake build tsunagi-grpc/protoc-gen-tsunagi > plugin.log 2>&1; check "the plugin for protoc" $? plugin.log
# In place of `protoc`: what it has sent. The answer has the file in it.
.lake/packages/tsunagi-grpc/grpc/.lake/build/bin/protoc-gen-tsunagi < "$root/tests/grpc/talk.request" | LC_ALL=C sed -n '/module$/,$p' | LC_ALL=C sed '1s/.*/module/' > Talk/Talk.lean
$low lake build hello > hello.log 2>&1; check "the example for gRPC" $? hello.log
.lake/build/bin/hello & p=$!; sleep .5; printf '\0\0\0\0\5\12\3Ann' | curl -s -m 5 --http2-prior-knowledge -H 'content-type: application/grpc' --data-binary @- http://127.0.0.1:18205/test.v1.Talk/One | tr '\0' . > a; kill $p
grep -q "hello Ann" a; check "it answers" $? a
)
(alone > "$d/alone.out" 2>&1; web > "$d/web.out" 2>&1; login > "$d/login.out" 2>&1; orders > "$d/orders.out" 2>&1) &
(data > "$d/data.out" 2>&1; paper > "$d/paper.out" 2>&1; calls > "$d/calls.out" 2>&1) &
wait
for t in alone web data paper calls login orders; do cat "$d/$t.out"; done
[ ! -e "$d/bad" ] && echo pass
