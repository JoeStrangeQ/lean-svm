#!/usr/bin/env bash
# Fetch Solanalib at the pinned commit next to this worktree and apply the Lean 4.36 / no-Mathlib patch.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dest="$here/../../../solanalib"
rev=8f3f5c6dcf4de6e175fecaefe6d589bdeb0b047e
if [ ! -d "$dest/.git" ]; then
  git clone https://github.com/solana-foundation/leanprover-solanalib "$dest"
fi
cd "$dest"
git checkout -q "$rev"
git apply --check "$here/solanalib.patch" 2>/dev/null && git apply "$here/solanalib.patch" || echo "patch already applied"
