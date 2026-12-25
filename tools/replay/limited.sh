#!/usr/bin/env bash
# limited.sh COMMAND...: run a command in a memory-limited control group of a GitHub runner, so that it can never starve the runner.
set -euo pipefail
cg=/sys/fs/cgroup/leanreplay
sudo mkdir -p "$cg"
echo 13G | sudo tee "$cg/memory.max" > /dev/null
echo 38G | sudo tee "$cg/memory.swap.max" > /dev/null
echo $$ | sudo tee "$cg/cgroup.procs" > /dev/null
grep -q leanreplay /proc/self/cgroup || { echo "REPLAY-FAIL not in the memory-limited group"; exit 1; }
exec "$@"
