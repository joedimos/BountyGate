#!/bin/bash
# Installs what `bountygate` needs on a GitHub runner: a sandbox that works, and Lean.
set -euo pipefail

# Lean files can run code while they compile, so nothing here may run without the sandbox.
if [ "$RUNNER_OS" != Linux ]; then
  echo "::error::This action needs a Linux runner, because its sandbox does"
  exit 1
fi
command -v bwrap > /dev/null || { sudo apt-get update -q; sudo apt-get install -yq bubblewrap; }
# Ubuntu 24.04 stops ordinary users from creating the namespaces that bubblewrap needs.
if ! bwrap --ro-bind / / --unshare-all true; then
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
  bwrap --ro-bind / / --unshare-all true
fi
if ! command -v lean > /dev/null; then
  curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar -xz -C "$RUNNER_TEMP"
  "$RUNNER_TEMP/elan-init" -y --no-modify-path --default-toolchain "leanprover/lean4:$LEAN_VERSION"
  echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
fi
