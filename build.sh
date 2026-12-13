#!/usr/bin/env bash
# Build against this project's own lake environment: Mathlib at the revision
# Tau Ceti pins (31ce06ea), plus Tau Ceti itself. Previously this borrowed
# ../HypermapTutte's LEAN_PATH, which pinned a different Mathlib (6ebcce37).
# Usage: ./build.sh [Module ...]   (default: every module in dependency order)
set -e
cd "$(dirname "$0")"
ROOT=$(pwd -W 2>/dev/null || pwd)
BASE=$(lake env printenv LEAN_PATH)
OUT=".lake/build/lib/lean"
mkdir -p "$OUT/ShaliziPhylo"
export LEAN_PATH="$BASE;$ROOT/$OUT"
MODS=${@:-$(cat modules.txt)}
for m in $MODS; do
  f="${m//.//}.lean"
  echo "== $m"
  lean -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "$f"
done
