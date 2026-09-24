import Mathlib.Data.Complex.Basic

/-!
# Stage 6 CH2 Covariance Target

This file names the projective-unitary covariance targets for the CH2 core.
It contains checked bookkeeping statements only; geometric proofs are supplied
by later structures preserving the Hermitian form.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u

/-- Minimal raw Hermitian data for covariance statements. -/
structure RawCovariantHermitianForm where
  V : Type u
  h : V -> V -> Complex

namespace RawCovariantHermitianForm

def pairNumerator (H : RawCovariantHermitianForm) (z w : H.V) : Complex :=
  H.h z w * H.h w z

def pairDenominator (H : RawCovariantHermitianForm) (z w : H.V) : Complex :=
  H.h z z * H.h w w

def gramDet2 (H : RawCovariantHermitianForm) (z w : H.V) : Complex :=
  H.pairDenominator z w - H.pairNumerator z w

def tripleProduct (H : RawCovariantHermitianForm) (x y z : H.V) : Complex :=
  - (H.h x y * H.h y z * H.h z x)

noncomputable def crossRatio (H : RawCovariantHermitianForm) (a b c d : H.V) : Complex :=
  (H.h c a * H.h d b) / (H.h d a * H.h c b)

/-- A raw Hermitian isometry, expressed only by preservation of the Hermitian
pairing.  Projective-unitary covariance is obtained by applying this statement
before quotienting by projective scale. -/
structure Isometry (H : RawCovariantHermitianForm) where
  map : H.V -> H.V
  preserves_h : ∀ z w : H.V, H.h (map z) (map w) = H.h z w

namespace Isometry

variable {H : RawCovariantHermitianForm} (g : H.Isometry)

theorem pairNumerator_map (z w : H.V) :
    H.pairNumerator (g.map z) (g.map w) = H.pairNumerator z w := by
  simp [RawCovariantHermitianForm.pairNumerator, g.preserves_h]

theorem pairing_map (z w : H.V) :
    H.h (g.map z) (g.map w) = H.h z w :=
  g.preserves_h z w

theorem pairingZero_map (z w : H.V) :
    H.h (g.map z) (g.map w) = 0 ↔ H.h z w = 0 := by
  simp [g.preserves_h]

theorem pairDenominator_map (z w : H.V) :
    H.pairDenominator (g.map z) (g.map w) = H.pairDenominator z w := by
  simp [RawCovariantHermitianForm.pairDenominator, g.preserves_h]

theorem gramDet2_map (z w : H.V) :
    H.gramDet2 (g.map z) (g.map w) = H.gramDet2 z w := by
  simp [RawCovariantHermitianForm.gramDet2, pairNumerator_map, pairDenominator_map]

theorem tripleProduct_map (x y z : H.V) :
    H.tripleProduct (g.map x) (g.map y) (g.map z) =
      H.tripleProduct x y z := by
  simp [RawCovariantHermitianForm.tripleProduct, g.preserves_h]

theorem crossRatio_map (a b c d : H.V) :
    H.crossRatio (g.map a) (g.map b) (g.map c) (g.map d) =
      H.crossRatio a b c d := by
  simp [RawCovariantHermitianForm.crossRatio, g.preserves_h]

end Isometry
end RawCovariantHermitianForm

inductive CH2CovariantPrimitive where
  | projectiveAction
  | strata
  | pairInvariant
  | quadrance
  | polarSpread
  | triplePhase
  | crossRatio
  | chainIncidence
  | chainCrossRatio
  | contactClass
  | normalizedKernel
deriving DecidableEq, Repr

inductive CH2CovarianceStatus where
  | algebraic
  | contactAnalytic
  | kernelAnalytic
deriving DecidableEq, Repr

def covarianceStatus : CH2CovariantPrimitive -> CH2CovarianceStatus
  | .projectiveAction => .algebraic
  | .strata => .algebraic
  | .pairInvariant => .algebraic
  | .quadrance => .algebraic
  | .polarSpread => .algebraic
  | .triplePhase => .algebraic
  | .crossRatio => .algebraic
  | .chainIncidence => .algebraic
  | .chainCrossRatio => .algebraic
  | .contactClass => .contactAnalytic
  | .normalizedKernel => .kernelAnalytic

theorem projectiveAction_covariance_is_algebraic :
    covarianceStatus .projectiveAction = .algebraic := rfl

theorem strata_covariance_is_algebraic :
    covarianceStatus .strata = .algebraic := rfl

theorem chainIncidence_covariance_is_algebraic :
    covarianceStatus .chainIncidence = .algebraic := rfl

theorem chainCrossRatio_covariance_is_algebraic :
    covarianceStatus .chainCrossRatio = .algebraic := rfl

theorem contactClass_covariance_is_contactAnalytic :
    covarianceStatus .contactClass = .contactAnalytic := rfl

theorem normalizedKernel_covariance_is_kernelAnalytic :
    covarianceStatus .normalizedKernel = .kernelAnalytic := rfl

end UniversalHermitianClosureGeometryCH2
end Drk
