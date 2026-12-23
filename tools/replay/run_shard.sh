#!/usr/bin/env bash
# run_shard.sh N: replay shard N of tools/replay/shards.txt; everything goes to replay-logs/shard-N.log.
set -euo pipefail
n=$1; mkdir -p replay-logs; log=replay-logs/shard-$n.log
awk -v n="$n" '$1 == n {print $2}' tools/replay/shards.txt > "$RUNNER_TEMP/set"
R=(lake env lean --run tools/ReplaySet.lean)
(while sleep 10; do awk '/MemAvailable|SwapFree/ {printf "%s %d MB  ", $1, $2/1024} END {print ""}' /proc/meminfo; done > "replay-logs/memory-$n.txt") &
mem=$!; trap 'kill $mem 2>/dev/null || true' EXIT
{
  echo "SHARD $n"
  echo "BUILD-SHA256 $BUILD_SHA256"
  "${R[@]}" plan "$RUNNER_TEMP/set" "$RUNNER_TEMP/plan"
  "${R[@]}" decls "$RUNNER_TEMP/plan"
  "${R[@]}" replay "$RUNNER_TEMP/plan"
} 2>&1 | tee "$log" | grep -vE '^REPLAY-(DECLS|MODULE|SKIP) '
grep -q '^REPLAY-OK ' "$log"
echo "lowest free memory (MB): $(sed -E 's/MemAvailable: ([0-9]+).*/\1/' "replay-logs/memory-$n.txt" | sort -n | head -1)"
