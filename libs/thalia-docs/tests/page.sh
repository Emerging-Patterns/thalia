#!/usr/bin/env bash
# src/page.bend is what page/page.html gives, hashes of the policy and all.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I page/generate.py --check
