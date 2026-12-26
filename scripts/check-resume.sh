#!/usr/bin/env bash
# check-resume.sh RUN_ID: may this build continue from the compiled files of that earlier full build run?
# Only if it was a full build in this repository, and since its commit nothing changed but the text of Lean files, the documents and
# the checking tools named below. Needs GH_TOKEN and the full git history.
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
stop() { echo "not continuing from run $run: $1"; [ -z "${2:-}" ] || echo "$2"; exit 1; }
git() { command git -c core.quotePath=off "$@"; }

# 1. The files that fix the toolchain, the packages and the options are the same bytes, and there is no second Lake file.
for f in lean-toolchain lake-manifest.json lakefile.toml; do
  { [ -f "$f" ] && [ ! -L "$f" ]; } || stop "$f is missing or is a link"
  git show "$built:$f" | cmp -s - "$f" || stop "$f is not the same as in the built commit"
done
if [ -e lakefile.lean ] || [ -L lakefile.lean ]; then stop "there is a lakefile.lean"; fi

# 2. The list of Lean files that the build reads is the same: none added, removed, renamed or turned into a link.
sources='^(HodgeLean\.lean|(HodgeLean|HodgeConjecture|Other)/.*\.lean)$'
list() { git ls-tree -r "$1" | awk -F'\t' -v s="$sources" '$2 ~ s { split($1, m, " "); print m[1], $2 }'; }
before=$(list "$built"); now=$(list HEAD)
[ -n "$before" ] || stop "no Lean files found in the built commit"
[ "$before" = "$now" ] || stop "the list of Lean files differs (< built commit, > this commit):" "$(diff <(echo "$before") <(echo "$now") | grep '^[<>]')"
links=$(grep -v '^100' <<<"$now" || true)
[ -z "$links" ] || stop "Lean files that are links:" "$links"

# 3. Nothing else changed but these documents and the tools that only check a finished build.
changed=$(git diff --no-renames --name-only "$built" HEAD)
other=$(grep -vE "$sources" <<<"$changed" | grep -vE \
  '^((docs|licenses|tools)/.*|README\.md|NOTICE|LICENSE|CITATION\.cff|scripts/check-(axioms|resume)\.sh|\.github/workflows/replay\.yml)$' || true)
[ -z "$other" ] || stop "changed since then:" "$other"

# 4. The text of these Lean files changed. Lake compares the hash of every source file with the one in its trace, compiles the changed
# ones again, and then each module that imports a compiled file with new content.
lean=$(grep -E "$sources" <<<"$changed" || true)
[ -z "$lean" ] || echo "$lean"
echo "continuing from run $run, commit $built; Lean files changed since then: $(grep -c . <<<"$lean" || true)"
