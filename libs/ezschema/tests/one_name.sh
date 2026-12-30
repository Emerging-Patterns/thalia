#!/usr/bin/env bash
# No file here gives the package a second name (../dev.nix).
cd "$(dirname "$0")/.." || exit 1
for file in LICENSE README.md; do
  if [ -e "$file" ]; then echo "$file gives ezschema a second name" >&2; exit 1; fi
done
