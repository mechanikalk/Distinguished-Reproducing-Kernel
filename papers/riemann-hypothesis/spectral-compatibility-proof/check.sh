#!/bin/sh
set -eu
check_transport=false
if [ "$#" -ne 0 ]; then
  if [ "$#" -ne 1 ] || [ "$1" != "--with-transport" ]; then
    printf 'Usage: %s [--with-transport]\n' "$0" >&2
    exit 2
  fi
  check_transport=true
fi
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../../.."
lake build Drk.Papers.Common.Reproduction
proof_build=$(mktemp -d "${TMPDIR:-/tmp}/rh-spectral-proof.XXXXXX")
trap 'rm -rf "$proof_build"' EXIT HUP INT TERM
lake env lean -DwarningAsError=true -o "$proof_build/SpectralCompatibility.olean" \
  "$here/SpectralCompatibility.lean"
lean_path=$(lake env printenv LEAN_PATH)
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/KernelRootConstruction.olean" \
  "$here/../root-packet-proof/lean/KernelRootConstruction.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/AlgebraicClosure.olean" \
  "$here/AlgebraicClosure.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ExactKernelReproduction.olean" \
  "$here/ExactKernelReproduction.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/KernelGeneratedAction.olean" \
  "$here/KernelGeneratedAction.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/RootScalarClosure.olean" \
  "$here/RootScalarClosure.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ArithmeticKernelReturn.olean" \
  "$here/ArithmeticKernelReturn.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/JointKernelCharacteristic.olean" \
  "$here/JointKernelCharacteristic.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/KernelDualAdjoint.olean" \
  "$here/KernelDualAdjoint.lean"
lake env lean -DwarningAsError=true "$here/RadialSectionChecks.lean"
if [ "$check_transport" = true ]; then
  lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
    -o "$proof_build/KernelCoreTransport.olean" \
    "$here/KernelCoreTransport.lean"
  lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
    "$here/GeneratedReadoutTransport.lean"
fi
