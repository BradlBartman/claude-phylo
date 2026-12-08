#!/usr/bin/env bash
# Offline build: reuses the Mathlib build of ../HypermapTutte (same toolchain and Mathlib rev).
# Usage: ./build.sh [Module ...]   (default: every module in dependency order)
set -e
cd "$(dirname "$0")"
ROOT=$(pwd -W 2>/dev/null || pwd)
BASE=$(cd ../HypermapTutte && lake env printenv LEAN_PATH)
OUT=".lake/build/lib/lean"
mkdir -p "$OUT/ShaliziPhylo"
export LEAN_PATH="$BASE;$ROOT/$OUT"
MODS=${@:-$(cat modules.txt)}
for m in $MODS; do
  f="${m//.//}.lean"
  echo "== $m"
  lean -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "$f"
done
