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
lake build Drk.Papers.Common.Reproduction Mathlib.NumberTheory.LSeries.SumCoeff \
  Mathlib.MeasureTheory.Function.Floor Mathlib.Analysis.Fourier.LpSpace \
  Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff Mathlib.Analysis.Complex.BorelCaratheodory \
  Mathlib.Analysis.Complex.HasPrimitives Mathlib.NumberTheory.LSeries.HurwitzZetaValues \
  Mathlib.Analysis.Fourier.Inversion Mathlib.Analysis.Complex.Hadamard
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
  -o "$proof_build/TwoSidedClosure.olean" \
  "$here/TwoSidedClosure.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ScaleOrbitClosure.olean" \
  "$here/ScaleOrbitClosure.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/FractionalPartMellin.olean" \
  "$here/FractionalPartMellin.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/NymanBeurlingFamily.olean" \
  "$here/NymanBeurlingFamily.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ScaleSemigroup.olean" \
  "$here/ScaleSemigroup.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/MellinPlancherel.olean" \
  "$here/MellinPlancherel.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ZetaGrowth.olean" \
  "$here/ZetaGrowth.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ZetaInverseGrowth.olean" \
  "$here/ZetaInverseGrowth.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/BaezDuarteApproximant.olean" \
  "$here/BaezDuarteApproximant.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/PerronKernel.olean" \
  "$here/PerronKernel.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/PerronMoebius.olean" \
  "$here/PerronMoebius.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/PerronShiftCriterion.olean" \
  "$here/PerronShiftCriterion.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ThreeCircles.olean" \
  "$here/ThreeCircles.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/ZetaEpsilonBound.olean" \
  "$here/ZetaEpsilonBound.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/PerronContourShift.olean" \
  "$here/PerronContourShift.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/MoebiusMeanValue.olean" \
  "$here/MoebiusMeanValue.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/BaezDuarteReduction.olean" \
  "$here/BaezDuarteReduction.lean"
lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
  -o "$proof_build/BaezDuarteClosure.olean" \
  "$here/BaezDuarteClosure.lean"
lake env lean -DwarningAsError=true "$here/RadialSectionChecks.lean"
if [ "$check_transport" = true ]; then
  lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
    -o "$proof_build/KernelCoreTransport.olean" \
    "$here/KernelCoreTransport.lean"
  lake env env LEAN_PATH="$proof_build:$lean_path" lean -DwarningAsError=true \
    "$here/GeneratedReadoutTransport.lean"
fi
