#!/usr/bin/env bash
# check-resume.sh RUN_ID: may this build continue from the compiled files of that earlier full build run?
# Only if it was a full build in this repository of the same sources. Needs GH_TOKEN and the full git history.
set -euo pipefail
run=$1
[[ "$run" =~ ^[0-9]+$ ]] || { echo "not a run id"; exit 1; }
j=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run")
want() { got=$(jq -r "$1" <<<"$j"); [ "$got" = "$2" ] || { echo "resumed run: $1 is '$got', expected '$2'"; exit 1; }; }
want .repository.full_name "$GITHUB_REPOSITORY"
want .head_repository.full_name "$GITHUB_REPOSITORY"
want .path .github/workflows/full-build.yml
built=$(jq -r .head_sha <<<"$j")
git merge-base --is-ancestor "$built" HEAD || { echo "the built commit is not an ancestor of this one"; exit 1; }
other=$(git diff --no-renames --name-only "$built" HEAD |
  grep -vE '^(docs|tools|scripts|licenses|\.github)/|^(README\.md|NOTICE|LICENSE|CITATION\.cff)$' || true)
[ -z "$other" ] || { echo "sources changed since run $run:"; echo "$other"; exit 1; }
echo "continuing from run $run, commit $built, same sources"
