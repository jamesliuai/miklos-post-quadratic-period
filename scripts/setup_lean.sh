#!/bin/sh
# Reproduce the pinned toolchain and dependency setup in this workspace.
set -eu
research_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$research_root"
mkdir -p .tools
export ELAN_HOME="$research_root/.tools/elan"
export XDG_CACHE_HOME="$research_root/.tools/cache"
export PATH="$research_root/.tools/elan/bin:$PATH"
if [ ! -x "$ELAN_HOME/bin/elan" ]; then
  curl -L --fail https://raw.githubusercontent.com/leanprover/elan/3cc76985a1becb3c03cd65c1c5007e6f186ae474/elan-init.sh -o .tools/elan-init.sh
  sh .tools/elan-init.sh -y --no-modify-path --default-toolchain "$(cat lean-toolchain)"
fi
# Resolve the committed manifest without updating any pinned revisions.
MATHLIB_NO_CACHE_ON_UPDATE=1 "$ELAN_HOME/bin/lake" env lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
# Run the cache client in Lean to avoid the historical macOS linker issue.
"$ELAN_HOME/bin/lake" build Cache.Main
"$ELAN_HOME/bin/lake" env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Data.Nat.Find Mathlib.Data.Nat.GCD.Basic Mathlib.Tactic Mathlib.Data.Complex.Basic Mathlib.Data.Int.GCD Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.OrderOfElement
"$ELAN_HOME/bin/lean" --version
