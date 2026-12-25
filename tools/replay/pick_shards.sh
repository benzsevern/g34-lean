#!/usr/bin/env bash
# pick_shards.sh "LIST": the shards of this run, as `shards=[..]`, and `pilot=` with the same numbers if LIST names some. An empty
# LIST means all shards. LIST: numbers separated by spaces or commas; anything else is an error, never a full run.
set -euo pipefail
all=$(cut -d' ' -f1 tools/replay/shards.txt | sort -nu)
if [ -z "$1" ]; then echo "shards=$(jq -cs . <<< "$all")"; echo "pilot="; exit 0; fi
[[ "$1" =~ ^[0-9]+([,\ ]+[0-9]+)*$ ]] || { echo "not a list of shard numbers" >&2; exit 1; }
pick=$(tr -s ', ' '\n' <<< "$1")  # in the given order: a pilot runs one shard after the other
[ -z "$(sort -n <<< "$pick" | uniq -d)" ] || { echo "a shard is listed twice" >&2; exit 1; }
bad=$(comm -23 <(sort <<< "$pick") <(sort <<< "$all"))
[ -z "$bad" ] || { echo "no such shard:" "$bad" >&2; exit 1; }
echo "shards=$(jq -cs . <<< "$pick")"; echo "pilot=$(xargs <<< "$pick")"
