#!/usr/bin/env bash
# run_shard.sh N: replay shard N of tools/replay/shards.txt; everything goes to replay-logs/shard-N.log.
set -euo pipefail
n=$1; mkdir -p replay-logs; log=replay-logs/shard-$n.log
awk -v n="$n" '$1 == n {print $2}' tools/replay/shards.txt > "$RUNNER_TEMP/set"
# The replay runs in its own memory-limited control group, so that it can never starve the runner.
cg=/sys/fs/cgroup/leanreplay
sudo mkdir -p "$cg"
echo 13G | sudo tee "$cg/memory.max" > /dev/null
echo 38G | sudo tee "$cg/memory.swap.max" > /dev/null
replay() {
  CG=$cg bash -c 'echo $$ | sudo tee "$CG/cgroup.procs" > /dev/null
    grep -q leanreplay /proc/self/cgroup || { echo "REPLAY-FAIL not in the memory-limited group"; exit 1; }
    exec lake env lean --run tools/ReplaySet.lean "$@"' _ "$@"
}
# Every 10 s to a file, every 5 min to the console: memory, and how many modules are done.
(i=0; while sleep 10; do
  m=$(awk '/MemAvailable|SwapFree/ {printf "%s %d MB  ", $1, $2/1024}' /proc/meminfo); echo "$m" >> "replay-logs/memory-$n.txt"
  i=$((i + 1)); if [ $((i % 30)) = 0 ]; then echo "$(date -u +%T) $m modules done: $(grep -c '^REPLAY-MODULE ' "$log" || true)"; fi
done) &
mem=$!; trap 'kill $mem 2>/dev/null || true' EXIT
{
  echo "SHARD $n"
  echo "BUILD-SHA256 $BUILD_SHA256"
  replay plan "$RUNNER_TEMP/set" "$RUNNER_TEMP/plan"
  replay decls "$RUNNER_TEMP/plan"
  replay replay "$RUNNER_TEMP/plan"
} 2>&1 | tee "$log" | awk '/^REPLAY-(DECLS|SKIP) / {next}
  /^REPLAY-MODULE / {split($NF, t, "="); if (t[2] < 60000) next} {print; fflush()}'
grep -q '^REPLAY-OK ' "$log"
echo "lowest free memory (MB): $(sed -E 's/MemAvailable: ([0-9]+).*/\1/' "replay-logs/memory-$n.txt" | sort -n | head -1)"
