#!/bin/sh
# All tests. Independent ones run together; they mostly wait. Needs cc and python3.
# Ports 18060 to 18062, 18190 to 18209 and 18220 to 18250 and 18256 to 18286, 18291 to 18314 must be free. The real PostgreSQL has tests of its own, `tests/postgres/real.py`, `memo.py`, `calendars.py` and `staff.py` there, so has gRPC with others, `tests/grpc/real.py`, so has RabbitMQ, `real.py`, `realsend.py`, `realtake.py`, `realstay.py` and `cluster.py` in `tests/rabbitmq`, so have both together, `tests/rabbitmq-postgres/real.py`, so has Redis, `tests/redis/real.py`, so have Prometheus and Grafana, `tests/metrics/real.py`, and containers, `tests/docker.py`.
cd "$(dirname "$0")/.." || exit 1
root=$PWD; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; bad=0
export PATH="$root/.toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux/bin:$PATH" LEAN_NUM_THREADS=2
low="nice -n 19 ionice -c3"
$low lake build > "$d/log" 2>&1 || { echo "FAIL Tsunagi"; cat "$d/log"; exit 1; }
# `tsunagi-http`, `tsunagi-postgres`, `tsunagi-grpc`, `tsunagi-oidc`, `tsunagi-pdf`, `tsunagi-rabbitmq`, `tsunagi-rabbitmq-postgres`, `tsunagi-redis` and the libraries of `programs`, for the tests that only ask Lean.
(cd programs && $low lake build tsunagi-http/TsunagiHttp tsunagi-postgres/TsunagiPostgres tsunagi-grpc/TsunagiGrpc tsunagi-oidc/TsunagiOidc tsunagi-pdf/TsunagiPdf tsunagi-rabbitmq/TsunagiRabbitmq tsunagi-rabbitmq-postgres/TsunagiRabbitmqPostgres tsunagi-redis/TsunagiRedis shared) > "$d/log" 2>&1 || { echo "FAIL the packages"; cat "$d/log"; exit 1; }
if grep -q "warning" "$d/log"; then echo "FAIL warnings"; cat "$d/log"; bad=1; fi
# What a library has to say goes into the log or back to the program, and never to stderr or stdout by itself.
if grep -nE '(^|[;>])[[:space:]]*(Tsunagi\.)?(print|write)([[:space:]]+(text|data)=|[[:space:]]*(;|$))|eprint|IO\.print' $(find Tsunagi http/TsunagiHttp postgres/TsunagiPostgres grpc/TsunagiGrpc oidc/TsunagiOidc pdf/TsunagiPdf rabbitmq/TsunagiRabbitmq rabbitmq-postgres/TsunagiRabbitmqPostgres redis/TsunagiRedis -name '*.lean' ! -path 'Tsunagi/Run/*' ! -path 'Tsunagi/Check/*' ! -path Tsunagi/Log.lean); then echo "FAIL a library writes by itself"; bad=1; fi
run() { name=$1; shift; ( t=$(date +%s); if "$@" > "$d/$name.log" 2>&1; then echo "pass $name ($(($(date +%s) - t)) s)"; else echo "FAIL $name"; grep -v "^ok" "$d/$name.log"; exit 1; fi ) & jobs="$jobs $!"; }
# Functions that only the proofs use, but which Lean compiles: large ones make the build slow, see `perform_safe`.
only=$(cat $(find .lake/build/ir -name '*.c') | awk '/^LEAN_EXPORT .*\{$/ {if (n ~ /splitter/ && NR - s > 1000) print n; n = $0; s = NR}')
if [ -n "$only" ]; then echo "FAIL compiled for proofs only: $only"; bad=1; fi
# This one builds everything once more, so it takes longest.
run package tests/linux/package.sh
# The programs, with other ports.
mkdir "$d/p"; cp -r programs/*/ "$d/p"; cp tests/linux/Real.lean tests/Inboxes.lean lean-toolchain "$d/p"; sed "s|path = \"..|path = \"$root|" programs/lakefile.toml > "$d/p/lakefile.toml"
printf '\n[[lean_exe]]\nname = "real"\nroot = "Real"\n\n[[lean_exe]]\nname = "inboxes"\nroot = "Inboxes"\n' >> "$d/p/lakefile.toml"
cd "$d/p" || exit 1
# Once more with the OpenSSL that comes with Lean.
sed "s/^public import Tsunagi.Tls$/&\npublic import Tsunagi.TlsInside/" Fetch/Main.lean > FetchInside.lean; printf '\n[[lean_exe]]\nname = "fetchinside"\nroot = "FetchInside"\n' >> lakefile.toml
port() { sed -i "s/$2/$3/" "$1.lean"; }
port Files/Main 18080 18220; port Web/Main 18084 18263; port Shelf/Main 18093 18296; port Proxy/Main 18080 18222; port Proxy/Main 18081 18223; port Visits/Main 18080 18224; port Store/Main 18086 18235; port Memo/Pages 18088 18231; port Measured/Main 18095 18298; port Measured/Main 18096 18299; port Site/Main '1808\([0-2]\)' '1806\1'
# With `FUNCTIONS=1` all programs are made by `tsu functions`. That takes long and some GB of memory, so it is only for changes there and in `Tsunagi/Run/`.
if [ -n "$FUNCTIONS" ]; then (cd "$root" && $low lake build Tsunagi.Functions && python3 -B tests/functions.py "$d/p") || { echo "FAIL functions"; exit 1; }; fi
$low lake build $(sed -n 's/^name = "\(.*\)"/\1/p' lakefile.toml | grep -v 'programs\|tsunagi\|shared') > "$d/log" 2>&1 || { echo "FAIL the programs"; cat "$d/log"; wait; exit 1; }
if grep -q "warning" "$d/log"; then echo "FAIL warnings"; cat "$d/log"; bad=1; fi
export MADE="$d/p/.lake/build/bin"
# With `BOOST=1` all programs are made as for a release: `lake build Some.Main:boost`. `tests/build.py` does the same with those of the tests. `real` and `inboxes` have no `tsu main`.
if [ -n "$BOOST" ]; then
  $low lake build $(sed -n 's/^root = "\(.*\)"/\1:boost/p' lakefile.toml | grep -v '^Real:\|^Inboxes:') > "$d/log" 2>&1 || { echo "FAIL the programs with boost"; cat "$d/log"; wait; exit 1; }
  cp -r "$MADE" "$d/made"; find .lake/build/boost -maxdepth 1 -type f -perm -u+x -exec cp {} "$d/made" \;; MADE="$d/made"
fi
cd "$root" || exit 1
sed 's/1808\([0-2]\)/1806\1/g' tests/site.py > "$d/site.py"
files() { PORT=18220 python3 -B tests/files.py "$MADE/files" many && PORT=18220 python3 -B tests/epoll.py "$MADE/files"; }
fuzz() { sed "s/PROGRAM$/$1/" tests/Fuzz.lean > "$d/p/Fuzz$1.lean"; cd "$d/p" && $low lake env lean "Fuzz$1.lean"; }
plans() { (cd programs && $low lake env lean ../tests/rabbitmq-postgres/Plans.lean); }
proofs() { (cd programs && $low lake env lean ../tests/Proofs.lean) > "$d/axioms"; ! grep -v "^'.*' \(depends on axioms: \[\(propext\|Classical.choice\|Quot.sound\|, \)*\]\|does not depend on any axioms\)$" "$d/axioms"; }
run files files
run web python3 -B tests/web.py "$MADE/web" 18263
run proxy python3 -B tests/proxy.py "$MADE/proxy" 18222 18223
run visits python3 -B tests/visits.py "$MADE/visits" 18224
run chat python3 -B tests/chat.py 18225 chat
run pool python3 -B tests/chat.py 18228 pool
memo() { python3 -B tests/memo.py 18231 && python3 -B tests/memo.py 18231 tls; }
run memo memo
run calendar python3 -B tests/calendars.py 18264 talk
run calendarkeep python3 -B tests/calendars.py 18265 keep
run calendartls python3 -B tests/calendars.py 18267 talk tls
run site python3 -B "$d/site.py" "$MADE/site" 0
run log python3 -B tests/log.py
run logmarks python3 -B tests/logmarks.py
run schedule python3 -B tests/schedule.py
run metrics python3 -B tests/metrics.py "$MADE/measured" 18298
run config python3 -B tests/config.py
run pack python3 -B tests/pack.py
run sent python3 -B tests/sent.py 18279
run senttls python3 -B tests/sent.py 18280 tls
run httplog python3 -B tests/httplog.py 18301
run httplogtls python3 -B tests/httplog.py 18302 tls
run drain python3 -B tests/drain.py 18291
run door python3 -B tests/door.py 18310
run rest python3 -B tests/rest.py 18311
run any python3 -B tests/any.py 18312
run storm python3 -B tests/storm.py 18314
run boost python3 -B tests/boost.py
run draintls python3 -B tests/drain.py 18292 tls
run gone python3 -B tests/gone.py 18269
run gonetls python3 -B tests/gone.py 18270 tls
run forms python3 -B tests/forms.py
run headers python3 -B tests/headers.py
run readjson python3 -B tests/readjson.py
run exact python3 -B tests/exact.py
run typedjson python3 -B tests/typedjson.py
run refuse python3 -B tests/refuse.py
run released python3 -B tests/released.py 18305
run places python3 -B tests/places.py
run threads python3 -B tests/threads.py
run tasks python3 -B tests/network.py 18236
run store python3 -B tests/store.py "$MADE/store" 18235
for t in sizes limited names watch status meter mirror; do run $t python3 -B tests/tools.py "$MADE" $t 18234; done
run tls python3 -B tests/tls.py "$MADE/fetch"
run tlsserver python3 -B tests/tlsserver.py 18237
run tlsinside python3 -B tests/tls.py "$MADE/fetchinside" inside
run tlsserverinside python3 -B tests/tlsserver.py 18240 inside
run resolv python3 -B tests/resolv.py
run command python3 -B tests/command.py
run addresses python3 -B tests/addresses.py
run names python3 -B tests/names.py 18242
run postgres python3 -B tests/postgres.py 18243
run postgrestls python3 -B tests/postgres.py 18247 tls
run several python3 -B tests/several.py 18256
run actors python3 -B tests/actors.py 18306
run actorsfunctions python3 -B tests/actors.py 18307 functions
run cells python3 -B tests/cells.py
run cellsfunctions python3 -B tests/cells.py functions
run when python3 -B tests/when.py 18308
run whenfunctions python3 -B tests/when.py 18309 functions
run crossing python3 -B tests/crossing.py 18258
run crossingfunctions python3 -B tests/crossing.py 18313 functions
run both python3 -B tests/both.py 18271
run bothtls python3 -B tests/both.py 18272 tls
run rabbitmq python3 -B tests/rabbitmq.py
run rabbitmqtls python3 -B tests/rabbitmq.py tls
run rabbitmqsend python3 -B tests/rabbitmqsend.py
run rabbitmqsendtls python3 -B tests/rabbitmqsend.py tls
run rabbitmqtake python3 -B tests/rabbitmqtake.py
run rabbitmqtaketls python3 -B tests/rabbitmqtake.py tls
run rabbitmqstay python3 -B tests/rabbitmqstay.py
run rabbitmqstaytls python3 -B tests/rabbitmqstay.py tls
run redis python3 -B tests/redis.py
run redistls python3 -B tests/redis.py tls
run grpc python3 -B tests/grpc.py 18273
run plugin python3 -B tests/plugin.py
run oidc python3 -B tests/oidc.py 18281
run oidcspa python3 -B tests/oidcspa.py 18284 "$MADE/spa"
run uploads python3 -B tests/uploads.py 18294
run uploadstls python3 -B tests/uploads.py 18295 tls
run shelf python3 -B tests/shelf.py "$MADE/shelf" 18296
run pdf python3 -B tests/pdf.py "$MADE/invoice"
run ask python3 -B tests/ask.py 18293
run crowd python3 -B tests/crowd.py 18297
run states python3 -B tests/states.py 18232
run fuzz fuzz Files.Main
run fuzzpool fuzz Front.Main
run fuzzweb fuzz Web.Main
run fuzzinboxes fuzz Inboxes
run proofs proofs
run rabbitmqpostgres plans
run early python3 -B tests/linux/early.py 18206
run broken python3 -B tests/linux/broken.py 18207
for j in $jobs; do wait "$j" || bad=1; done
# `real` alone: it makes so many calls in a limited time that the others would slow it down too much.
# After the rest too, as it needs several GB and so do they.
jobs=; run races $low tests/linux/races.sh; wait $jobs || bad=1
jobs=; run real tests/linux/real.sh 60000 "$MADE/real"; wait $jobs || bad=1
exit $bad
