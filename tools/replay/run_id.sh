#!/usr/bin/env bash
# run_id.sh: the run that a log belongs to. The coverage check wants this line in every log, so that all logs come from one run at one
# commit, and the logs of a pilot are not counted in a full run. REPLAY_MODE: full or pilot.
set -euo pipefail
[[ "${REPLAY_MODE:?}" = full || "$REPLAY_MODE" = pilot ]] || { echo "REPLAY_MODE is '$REPLAY_MODE'" >&2; exit 1; }
echo "mode=$REPLAY_MODE commit=${GITHUB_SHA:?} run=${GITHUB_RUN_ID:?}"
