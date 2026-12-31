#!/usr/bin/env bash
# A JavaScript build lives through large bodies on the stack Bun gives it.
set -euo pipefail
cd "$(dirname "$0")/.."

dir=$(mktemp -d)
bend tests/stack.bend -o "$dir/stack.js"
python3 tests/stack.py "$dir/stack.js"
