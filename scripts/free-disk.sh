#!/usr/bin/env bash
# Remove preinstalled software this project does not use from a GitHub-hosted runner.
set -euo pipefail
df -h /
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /usr/local/.ghcup /opt/hostedtoolcache \
  /usr/share/swift /usr/local/share/boost /usr/local/share/powershell /usr/local/share/chromium \
  /usr/lib/jvm /opt/az /opt/google /opt/microsoft /usr/local/julia* /usr/lib/google-cloud-sdk
sudo docker image prune -af > /dev/null 2>&1 || true
df -h /
