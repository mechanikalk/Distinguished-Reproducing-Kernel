#!/bin/sh
set -eu

diagnostics=false
case "${1:-}" in
  "") ;;
  --diagnostics) diagnostics=true ;;
  *) printf 'Usage: %s [--diagnostics]\n' "$0" >&2; exit 2 ;;
esac

script_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
repo_root=$(CDPATH= cd "$script_dir/../../../.." && pwd)
cd "$repo_root"

# Compile the existing arithmetic proof for import without modifying its source
# directory or relying on a stale .olean from an earlier check.
proof_build=$(mktemp -d "${TMPDIR:-/tmp}/rh-root-proof.XXXXXX")
trap 'rm -rf "$proof_build"' EXIT HUP INT TERM
companion="$repo_root/papers/riemann-hypothesis/spectral-compatibility-proof"
lake env lean -DwarningAsError=true -o "$proof_build/SpectralCompatibility.olean" \
  "$companion/SpectralCompatibility.lean"
lake env lean -DwarningAsError=true -o "$proof_build/RealZeroExclusion.olean" \
  "$script_dir/RealZeroExclusion.lean"
lean_path=$(lake env printenv LEAN_PATH)
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/KernelRootConstruction.olean" "$script_dir/KernelRootConstruction.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/AlgebraicClosure.olean" "$companion/AlgebraicClosure.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  "$script_dir/RootPacket.lean"
lake env lean -DwarningAsError=true "$script_dir/NativeResolventRoot.lean"

# The cubic denominator-shift diagnostic is not a premise of the proof.
if "$diagnostics"; then
  lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
    "$script_dir/KernelTransport.lean"
fi
