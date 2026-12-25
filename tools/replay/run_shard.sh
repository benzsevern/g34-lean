#!/usr/bin/env bash
# run_shard.sh N: shard N of tools/replay/shards.txt, all steps; everything goes to replay-logs/shard-N.log. A step that fails ends
# the shard, and the log then has no REPLAY-OK line.
# Reads: .lake/build (from unpack.sh), LEAN_PATH, RUNNER_TEMP, and the variables of run_id.sh. REPLAY_RUN: the wrapper that limits the memory (empty: none).
set -euo pipefail
n=$1; sha=$(cat .lake/build/archive.sha256); here=$(cd "$(dirname "$0")/.." && pwd); mkdir -p replay-logs; log=replay-logs/shard-$n.log
export REPLAY_TOOL=${REPLAY_TOOL:-$here/ReplayView.lean}
read -ra wrap <<< "${REPLAY_RUN-$here/replay/limited.sh}"
run=$("$here/replay/run_id.sh")
awk -v n="$n" '$1 == n {print $2}' tools/replay/shards.txt > "$RUNNER_TEMP/set"
step() {
  local s; s=$(date +%s)
  ${wrap[@]+"${wrap[@]}"} lean --run "$REPLAY_TOOL" "$@"
  echo "step $1: $(( $(date +%s) - s )) s"
}
# Time and memory against the limits of the runner, in replay-logs/resources-N.txt: written every 10 s, so that a job that is stopped
# leaves its last state. JOB_T0: start of the set-up. LIMIT_MINUTES: the time limit of the job.
t0=${JOB_T0:-$(date +%s)}; cg=/sys/fs/cgroup/leanreplay
[ ${#wrap[@]} -gt 0 ] || cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
mb() { local v; v=$(cat "$cg/$1" 2> /dev/null) || v=none; if [[ "$v" =~ ^[0-9]+$ ]]; then echo $((v / 1048576)); else echo "$v"; fi; }
resources() {
  local out=replay-logs/resources-$n.txt
  echo "$(awk '/^MemAvailable/ {a = $2} /^SwapFree/ {s = $2} END {printf "%d %d", a/1024, s/1024}' /proc/meminfo) $( (cat "$cg/memory.stat" 2> /dev/null || true) |
    awk '$1 == "anon" {v = $2} END {print int(v/1048576)}')" >> "replay-logs/memory-$n.txt"
  echo "RESOURCES shard=$n minutes=$(( ($(date +%s) - t0 + 59) / 60 )) limit_minutes=${LIMIT_MINUTES:-none}" \
    "own_memory_peak_mb=$(awk '$3 > m {m = $3} END {print m + 0}' "replay-logs/memory-$n.txt")" \
    "with_file_cache_peak_mb=$(mb memory.peak) memory_limit_mb=$(mb memory.max)" \
    "swap_peak_mb=$(mb memory.swap.peak) swap_limit_mb=$(mb memory.swap.max)" \
    "lowest_available_mb=$(awk 'NR == 1 || $1 < m {m = $1} END {print m + 0}' "replay-logs/memory-$n.txt")" \
    "oom_kills=$( (cat "$cg/memory.events" 2> /dev/null || echo "oom_kill none") | awk '$1 == "oom_kill" {print $2}')" > "$out.new"
  mv "$out.new" "$out"
}
rm -f "replay-logs/memory-$n.txt"
(i=0; while resources; sleep 10; do
  i=$((i + 1)); if [ $((i % 30)) = 0 ]; then echo "$(date -u +%T) $(cut -d' ' -f3- "replay-logs/resources-$n.txt") modules done: $(grep -c '^REPLAY-MODULE ' "$log" || true)"; fi
done) &
mem=$!; trap 'kill $mem 2> /dev/null || true; wait $mem 2> /dev/null || true; resources || true' EXIT
{
  echo "SHARD $n"
  echo "REPLAY-RUN $run"
  echo "BUILD-SHA256 $sha"
  step plan "$RUNNER_TEMP/set" "$RUNNER_TEMP/plan"
  step decls "$RUNNER_TEMP/plan"
  step interface "$RUNNER_TEMP/plan"
  step replay "$RUNNER_TEMP/plan"
} 2>&1 | tee "$log" | awk '/^REPLAY-(DECLS|SKIP|VIEW) / {next}
  /^REPLAY-MODULE / {split($NF, t, "="); if (t[2] < 60000) next} {print; fflush()}'
grep -q '^REPLAY-OK ' "$log"
