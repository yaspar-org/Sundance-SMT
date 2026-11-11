#!/usr/bin/env bash
# Verify the Sundance top-level specification crate with Verus.
# Override the Verus binary with VERUS=/path/to/verus.
set -euo pipefail
VERUS="${VERUS:-$HOME/src/verus/source/target-verus/release/verus}"
cd "$(dirname "$0")/spec"
exec "$VERUS" --crate-type=lib --triggers-mode silent src/lib.rs "$@"
