#!/usr/bin/env bash
# add-swap.sh GB: replace the runner's swap by a file of that size. Run after unpacking, which needs the disk space.
set -euo pipefail
sudo swapoff -a || true
sudo fallocate -l "$1G" /swap-build
sudo chmod 600 /swap-build
sudo mkswap /swap-build
sudo swapon /swap-build
free -g; df -h /
