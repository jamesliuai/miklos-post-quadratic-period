#!/bin/sh
# Prefer the workspace-local Elan installation; otherwise use Lake on PATH.
set -eu
research_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$research_root"
export XDG_CACHE_HOME="$research_root/.tools/cache"
if [ -x "$research_root/.tools/elan/bin/lake" ]; then
  export ELAN_HOME="$research_root/.tools/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
exec lake "$@"
