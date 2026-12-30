#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
SRC="$DIR/certify_odd_lollipop.c"
BUILD_DIR="${C99_BUILD_DIR:-$DIR/.c99_build}"
mkdir -p "$BUILD_DIR"

CC="${CC:-gcc}"
FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

"$CC" -O0 $FLAGS "$SRC" -o "$BUILD_DIR/cert_O0"
"$CC" -O2 $FLAGS "$SRC" -o "$BUILD_DIR/cert_O2"
SAN_FLAGS="-fsanitize=undefined -fno-sanitize-recover=all"
if [ "${C99_WITH_ASAN:-0}" = "1" ]; then
  SAN_FLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all"
fi
"$CC" -O1 -g $FLAGS $SAN_FLAGS "$SRC" -o "$BUILD_DIR/cert_ubsan"

fma_count=$( (objdump -d "$BUILD_DIR/cert_O2" | grep -iE 'v?fn?m(add|sub)' || true) | wc -l | tr -d ' ' )
if [ "$fma_count" != "0" ]; then
  echo "FAIL: FMA=$fma_count (expected FMA=0)" >&2
  exit 1
fi
echo "FMA=0 (objdump -d cert_O2)"

"$BUILD_DIR/cert_O0" > "$BUILD_DIR/out_O0.txt"
"$BUILD_DIR/cert_O2" > "$BUILD_DIR/out_O2.txt"
"$BUILD_DIR/cert_ubsan" > "$BUILD_DIR/out_ubsan.txt"

sha_o0=$(sha256sum "$BUILD_DIR/out_O0.txt" | awk '{print $1}')
sha_o2=$(sha256sum "$BUILD_DIR/out_O2.txt" | awk '{print $1}')
sha_ub=$(sha256sum "$BUILD_DIR/out_ubsan.txt" | awk '{print $1}')

if [ "$sha_o0" != "$sha_o2" ] || [ "$sha_o0" != "$sha_ub" ]; then
  echo "FAIL: checksum mismatch between -O0, -O2, and UBSan ($sha_o0 vs $sha_o2 vs $sha_ub)" >&2
  exit 1
fi

echo "-O0 == -O2 == UBSan (sha256=$sha_o0)"

# Explicit paired sabotage control verification (MT-424)
control_exit=0
"$BUILD_DIR/cert_O2" --selftest > "$BUILD_DIR/selftest.txt" || control_exit=$?
if [ "$control_exit" -ne 0 ]; then
  echo "FAIL: unsabotaged control / sabotage selftest returned $control_exit" >&2
  exit 1
fi
cat "$BUILD_DIR/out_O2.txt"
rm -f "$BUILD_DIR/cert_O0" "$BUILD_DIR/cert_O2" "$BUILD_DIR/cert_ubsan" \
      "$BUILD_DIR/out_O0.txt" "$BUILD_DIR/out_O2.txt" "$BUILD_DIR/out_ubsan.txt" \
      "$BUILD_DIR/selftest.txt"
rmdir "$BUILD_DIR" 2>/dev/null || true
