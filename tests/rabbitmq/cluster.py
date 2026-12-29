#!/usr/bin/env python3
"""cluster.py [IMAGE]: three RabbitMQ as one cluster, each of which is killed once, one after the other, while programs send and receive. They must go on with the others, and nothing may be lost. See `there.py`. Not part of `tests/all.sh`."""
import concurrent.futures, os, re, signal, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + "/.."]; import build
from there import *
failed = 0; HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"; NET = NAME + "-net"; NODES = [f"{NAME}-{i}" for i in (1, 2, 3)]
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-2500:], flush=True)
def at(node, *l): r = docker("exec", "-u", "rabbitmq", node, *l); return r.stdout + r.stderr
def outside(node): return docker("port", node, "5672").stdout.split("\n")[0].rpartition(":")[2]
def together(node): return len(re.findall(r"rabbit@n\d", json.dumps((json.loads(r) if (r := docker("exec", "-u", "rabbitmq", node, "rabbitmqctl", "-q", "cluster_status", "--formatter", "json").stdout).startswith("{") else {}).get("running_nodes", [])))) == 3
def members(node): return [l.split("\t") for l in at(node, "rabbitmqctl", "-q", "list_queues", "name", "type", "members", "online", "messages").strip().split("\n")[1:]]
def whole(node): l = members(node); return len(l) == 2 and all(len(x) == 5 and x[3].count("rabbit@") == 3 for x in l)
with tempfile.TemporaryDirectory() as d, concurrent.futures.ThreadPoolExecutor(4) as pool:
    os.chmod(d, 0o755); made = pool.submit(build.build, d, "stay", open(HERE + "/Stay.lean").read(), HEAD); programs = []
    open(d + "/90.conf", "w").write("cluster_formation.peer_discovery_backend = classic_config\n" + "".join(f"cluster_formation.classic_config.nodes.{i} = rabbit@n{i}\n" for i in (1, 2, 3)))
    try:
        docker("network", "create", NET); cookie = os.urandom(16).hex()
        # All must have the same cookie, in a file that only RabbitMQ can read.
        begin = f"f=/var/lib/rabbitmq/.erlang.cookie; rm -f $f; printf %s {cookie} > $f; chown rabbitmq $f; chmod 400 $f; exec docker-entrypoint.sh rabbitmq-server"
        rs = list(pool.map(lambda i: docker("run", "-d", "--pull", "never", "--cpuset-cpus", CPUS, "--name", NODES[i], "--hostname", f"n{i + 1}", "--network", NET, "--network-alias", f"n{i + 1}", "-e", "RABBITMQ_DEFAULT_USER=ann", "-e", "RABBITMQ_DEFAULT_PASS=first", "-p", "127.0.0.1::5672", "-v", d + "/90.conf:/etc/rabbitmq/conf.d/90-test.conf:ro", "--entrypoint", "sh", IMAGE, "-c", begin), range(3)))
        check("three servers", all(r.returncode == 0 for r in rs), rs); ok, out = made.result(); check("the program", ok, out); check("they are one", until(lambda: all(pool.map(together, NODES)), 60), at(NODES[0], "rabbitmqctl", "cluster_status"))
        if failed: sys.exit(1)
        relays = [Relay(5672, n) for n in NODES]
        def go(n, first, queue="", count=0, size=1, pause=0, tenths=0): p = subprocess.Popen([d + "/stay", "127.0.0.1", str(relays[first].port), "ann", "first", ",".join(str(relays[(first + k) % 3].port) for k in (1, 2)), queue, *map(str, (count, size, pause, 40, tenths))], stdout=open(f"{d}/{n}.txt", "w"), stderr=subprocess.STDOUT); programs.append(p); return p
        def said(n): return open(f"{d}/{n}.txt").read()
        def done(*names): return [i for n in names for i in re.findall(r"^done (\S+)$", said(n), re.M)]
        # Each is with another server at first, and has the other two as `others`.
        takers = [go("take0", 0, queue="mail", tenths=3000), go("take1", 1, queue="mail", tenths=3000)]; until(lambda: all("connected" in said(f"take{i}") for i in (0, 1)), 15); check("the queues are on all three", until(lambda: whole(NODES[0]), 15), members(NODES[0])); sender = go("send", 2, count=100000, size=10, pause=20)
        for k, node in enumerate(NODES):
            time.sleep(1.5); other = NODES[(k + 1) % 3]; docker("kill", node); time.sleep(4); a = said("send").count("accepted "); b = len(done("take0", "take1")); time.sleep(2); x, y = said("send").count("accepted ") - a, len(done("take0", "take1")) - b
            check(f"without the {('first', 'second', 'third')[k]}, the others go on: {x * 5} messages a second", x > 10 and y > 100, (x, y, [said(n)[-300:] for n in ("send", "take0", "take1")])); docker("start", node); until(lambda: outside(node) != ""); relays[k].to = outside(node); check("and it comes back", until(lambda: together(node) and whole(other), 60), members(other))
        sender.send_signal(signal.SIGKILL); sender.wait(); sent = {i for l in re.findall(r"^accepted (\S+)$", said("send"), re.M) for i in l.split(",")}
        until(lambda: all(l[4] == "0" for l in members(NODES[0])), 20); time.sleep(1); got = done("take0", "take1"); lost = sent - set(got); left = re.findall(r"^left .{0,100}", said("send"), re.M)
        for n in ("send", "take0", "take1"): print(f"    {n}: {len(re.findall('^connected', said(n), re.M))} times connected")
        check(f"nothing is lost: {len(sent)} messages, {len(got) - len(set(got))} times one more than once", len(sent) > 3000 and not lost and not left, (len(sent), len(lost), sorted(lost)[:9], left[:3]))
    finally:
        for p in programs: p.kill()
        docker("rm", "-f", "-v", *NODES); docker("network", "rm", NET)
sys.exit(1 if failed else 0)
