#!/usr/bin/env bash
# check_build_run.sh RUN_ID: is this run a finished full build of the sources in this checkout?
# Needs GH_TOKEN, GITHUB_REPOSITORY and the full git history. Writes artifact= to GITHUB_OUTPUT.
set -euo pipefail
run=$1
[[ "$run" =~ ^[0-9]+$ ]] || { echo "not a run id"; exit 1; }
j=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run")
want() { got=$(jq -r "$1" <<<"$j"); [ "$got" = "$2" ] || { echo "build run: $1 is '$got', expected '$2'"; exit 1; }; }
want .repository.full_name "$GITHUB_REPOSITORY"
want .head_repository.full_name "$GITHUB_REPOSITORY"
want .path .github/workflows/full-build.yml
want .status completed
want .conclusion success
built=$(jq -r .head_sha <<<"$j")
echo "build run $run, commit $built; this checkout $(git rev-parse HEAD)"
git merge-base --is-ancestor "$built" HEAD || { echo "the built commit is not an ancestor of this one"; exit 1; }
# Everything the build reads must be unchanged; only documentation, tools and workflows may differ.
other=$(git diff --no-renames --name-only "$built" HEAD |
  grep -vE '^(docs|tools|scripts|licenses|\.github)/|^(README\.md|NOTICE|LICENSE|CITATION\.cff)$' || true)
[ -z "$other" ] || { echo "changed since the build:"; echo "$other"; exit 1; }
# Each stage that ran left one archive; the last one is the finished build.
n=$(gh api --paginate "repos/$GITHUB_REPOSITORY/actions/runs/$run/artifacts" \
  --jq '.artifacts[] | select(.expired | not) | .name' | sed -nE 's/^build-([0-9]+)$/\1/p' | sort -n | tail -1)
[ -n "$n" ] || { echo "no build archive in run $run"; exit 1; }
echo "artifact=build-$n" | tee -a "$GITHUB_OUTPUT"
