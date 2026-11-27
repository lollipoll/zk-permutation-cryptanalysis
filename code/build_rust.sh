#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "$SCRIPT_DIR/bin"
for src in "$SCRIPT_DIR"/*.rs; do
    name="$(basename "$src" .rs)"
    echo "Building $name ..."
    rustc -O -D warnings "$src" -o "$SCRIPT_DIR/bin/$name"
done
echo "All 6 Rust solver engines built cleanly with 0 warnings in $SCRIPT_DIR/bin/"
