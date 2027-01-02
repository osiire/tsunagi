#!/bin/sh
# Compares the table with the newest kernels of other systems, in virtual machines: `real.sh` there, then 24 more seeds.
# `vm.sh SYSTEM...`, by default `ubuntu:stonking fedora:45 amazon:6.12 amazon:6.18`; also what is not released yet, such as `fedora:rawhide`.
# For `amazon`, which is Amazon Linux 2023, the version is that of the kernel. The 24 seeds run on XFS there.
# Not part of `tests/all.sh`. Needs KVM, ssh, curl, python3 and qemu-system-x86 qemu-utils genisoimage, but not root.
# Images, 1 to 2 GB each, stay in CACHE (by default ~/.cache/tsunagi-vm). REAL: Real.lean, already compiled.
# Each machine has 4 processors and 4 GB, all run at once, and each can only be reached from this computer. It is gone afterwards.
cd "$(dirname "$0")/../.." || exit 1
root=$PWD; cache=${CACHE:-$HOME/.cache/tsunagi-vm}; low="nice -n 19 ionice -c3"
[ $# -gt 0 ] || set -- ubuntu:stonking fedora:45 amazon:6.12 amazon:6.18
for p in qemu-system-x86_64 qemu-img genisoimage ssh ssh-keygen curl python3; do command -v $p > /dev/null || { echo "FAIL no $p"; exit 1; }; done
[ -w /dev/kvm ] || { echo "FAIL /dev/kvm cannot be used"; exit 1; }
mkdir -p "$cache" && d=$(mktemp -d "$cache/run.XXXXXX") || exit 1
trap 'for f in "$d"/*/pid; do [ -f "$f" ] && kill "$(cat "$f")" 2> /dev/null; done; sleep 1; rm -rf "$d"' EXIT
trap 'exit 1' INT TERM
get() { curl -sSLf --retry 2 "$@"; }

if [ -z "$REAL" ]; then
  export PATH="$root/.toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux/bin:$PATH" LEAN_NUM_THREADS=2
  mkdir "$d/p"; cp tests/linux/Real.lean lean-toolchain "$d/p"
  printf 'name = "real"\n[[require]]\nname = "tsunagi"\npath = "%s"\n[[lean_exe]]\nname = "real"\nroot = "Real"\n' "$root" > "$d/p/lakefile.toml"
  (cd "$d/p" && $low lake build real) > "$d/log" 2>&1 || { echo "FAIL Real.lean"; cat "$d/log"; exit 1; }
  REAL="$d/p/.lake/build/bin/real"
fi
REAL=$(realpath "$REAL"); [ -x "$REAL" ] || { echo "FAIL no program $REAL"; exit 1; }
ssh-keygen -q -t ed25519 -N '' -C tsunagi -f "$d/key" || exit 1

# Sets `image`: the file in the cache, whose name begins with the checksum that it has.
image() { # KIND VERSION
  case $1 in
  ubuntu) for u in releases/$2/release daily/server/$2/current; do
      u=https://cloud-images.ubuntu.com/$u
      line=$(get "$u/SHA256SUMS" 2> /dev/null | grep 'server-cloudimg-amd64\.img$') && break
    done; sum=${line%% *}; file=${line##*\*} ;;
  fedora) for u in releases/$2 development/$2; do
      u=https://download.fedoraproject.org/pub/fedora/linux/$u/Cloud/x86_64/images
      sums=$(get "$u/" 2> /dev/null | grep -o 'Fedora-Cloud[^"<> ]*CHECKSUM' | head -n 1)
      [ -n "$sums" ] && line=$(get "$u/$sums" | grep '^SHA256 (Fedora-Cloud-Base-Generic-.*\.qcow2)') && break
    done; sum=${line##* }; file=${line#*(}; file=${file%%)*} ;;
  amazon) u=https://cdn.amazonlinux.com/al2023/os-images/latest/kvm
    line=$(get "$u/SHA256SUMS" | grep 'x86_64\.xfs\.gpt\.qcow2$'); sum=${line%% *}; file=${line##* } ;;
  *) echo "FAIL $1 is not known, only ubuntu, fedora and amazon"; return 1 ;;
  esac
  [ ${#sum} = 64 ] || { echo "FAIL no image of $1 $2"; return 1; }
  image="$cache/$(echo "$sum" | cut -c1-16)-$file"
  if [ ! -f "$image" ]; then
    get -o "$m/image" "$u/$file" || { echo "FAIL $u/$file does not come"; return 1; }
    echo "$sum  $m/image" | sha256sum -c --quiet || { echo "FAIL $file is not what its checksum says"; return 1; }
    mv "$m/image" "$image"
  fi
}

machine() { # KIND VERSION, in a directory of its own, `m`
  image "$1" "$2" || return 1
  printf 'instance-id: %s\nlocal-hostname: %s\n' "$1" "$1" > "$m/meta-data"
  printf '#cloud-config\nssh_authorized_keys:\n  - %s\n' "$(cat "$d/key.pub")" > "$m/user-data"
  genisoimage -quiet -o "$m/seed.iso" -V cidata -J -r "$m/user-data" "$m/meta-data" || return 1
  qemu-img create -q -f qcow2 -F qcow2 -b "$image" "$m/disk" 40G || return 1
  port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
  $low qemu-system-x86_64 -enable-kvm -cpu host -smp 4 -m 4096 -display none -monitor none -serial "file:$m/console" \
    -drive "file=$m/disk,if=virtio" -drive "file=$m/seed.iso,if=virtio,format=raw,readonly=on" \
    -netdev "user,id=n,hostfwd=tcp:127.0.0.1:$port-:22" -device virtio-net-pci,netdev=n,romfile= < /dev/null > "$m/qemu" 2>&1 &
  echo $! > "$m/pid"
  login=$1; [ "$1" != amazon ] || login=ec2-user
  in="ssh -q -i $d/key -p $port -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o ConnectTimeout=5 -o ServerAliveInterval=5 -o ServerAliveCountMax=4 $login@127.0.0.1"
  up "" || return 1
  before=$($in 'cat /proc/sys/kernel/random/boot_id')
  # The newest kernel that the system has.
  case $1 in
  ubuntu) $in 'cloud-init status --wait > /dev/null; sudo apt-get -qq update && sudo DEBIAN_FRONTEND=noninteractive apt-get -qq -y -o DPkg::Lock::Timeout=60 install linux-image-virtual' ;;
  fedora) $in 'sudo dnf -q -y upgrade --refresh kernel-core kernel-modules-core && { command -v script || sudo dnf -q -y install util-linux-script; }' ;;
  amazon) $in "cloud-init status --wait > /dev/null; sudo dnf -q -y install kernel$2 && { command -v script || sudo dnf -q -y install util-linux; } && sudo grubby --set-default \$(ls /boot/vmlinuz-$2.* | sort -V | tail -n 1)" ;;
  esac > "$m/log" 2>&1 < /dev/null || { echo "FAIL the kernel cannot be updated"; tail -n 8 "$m/log"; return 1; }
  # When it goes down, a connection may just go silent. So this and `up` have a limit.
  timeout 10 $in 'sudo systemctl --no-block reboot' < /dev/null; up "$before" || return 1
  runs=$($in 'uname -r'); newest=$($in 'ls /lib/modules | sort -V | tail -n 1')
  [ "$runs" = "$newest" ] || { echo "FAIL $runs runs, not $newest"; return 1; }
  echo "kernel $($in 'cat /proc/version_signature 2> /dev/null || uname -r')"
  tar -cf - tests/linux/real.sh | $in 'tar -xf -' && $in 'cat > real && chmod +x real' < "$REAL" || { echo "FAIL the test cannot be copied"; return 1; }
  $in 'sh tests/linux/real.sh 60000 ./real' < /dev/null > "$m/log" 2>&1; r=$?
  grep 'calls agree with the table\|^FAIL\|^no end' "$m/log"; echo "$(grep -c '^noticed, as it should be: wrong table' "$m/log") wrong tables noticed"
  [ $r = 0 ] || { tail -n 12 "$m/log"; return 1; }
  $in 'sh -s' < "$d/more" > "$m/log" 2>&1; r=$?; cat "$m/log"; return $r
}
up() { # BOOT: waits until the machine answers, and is not in this boot any more
  for i in $(seq 60); do
    b=$(timeout 10 $in 'cat /proc/sys/kernel/random/boot_id' 2> /dev/null < /dev/null) && [ "$b" != "$1" ] && return 0
    kill -0 "$(cat "$m/pid")" 2> /dev/null || { echo "FAIL qemu ended"; cat "$m/qemu"; return 1; }
    sleep 2
  done; echo "FAIL the machine does not answer"; tail -n 8 "$m/console"; return 1
}

# Runs in the machine. Four at a time, because the ports go by the seed.
cat > "$d/more" <<'MORE'
cd; mkdir more; bad=0
for round in 1 2 3 4 5 6; do
  pids=
  for i in 0 1 2 3; do
    s=$((4 * round + i)); mkdir "more/$s"
    (cd "more/$s" && echo hello > a && echo old > b && mkdir directory && ln -s /etc/passwd link && mkfifo pipe && ulimit -n $((30 + 20 * i)) &&
      exec timeout 25 ~/real $s 60000 0 $((30 + 20 * i)) < /dev/null > ~/more/$s.log 2>&1) & pids="$pids $!"
  done
  for p in $pids; do wait "$p" || bad=$((bad + 1)); done
done
cat more/*.log | grep '^[a-zA-Z/ ]* [a-z0-9]* *[0-9]*.\?$' | awk '{all += $3} END {print all + 0, "calls agree with the table, with 24 more seeds"}'
[ $bad = 0 ] || { echo "FAIL $bad of 24 seeds"; tail -n 4 more/*.log | head -n 30; exit 1; }
MORE

jobs=; bad=0
for s in "$@"; do
  m="$d/$s"; mkdir "$m" || exit 1
  (trap - EXIT; t=$(date +%s); machine "${s%%:*}" "${s#*:}" > "$m/told" 2>&1; r=$?
    [ -f "$m/pid" ] && kill "$(cat "$m/pid")" 2> /dev/null && rm "$m/pid"
    [ $r = 0 ] && w=pass || w=FAIL; echo "$w $s ($(($(date +%s) - t)) s)"; sed 's/^/  /' "$m/told"; exit $r) & jobs="$jobs $!"
done
for j in $jobs; do wait "$j" || bad=1; done
exit $bad
