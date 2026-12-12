import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.Tactic.Ring

/-!
The basic signed homogeneous carrier, independent of certificate modules and the
incidence-arithmetic layer.
The declarations retain their original `Concise.HermitianCycles` names so the
source-facing invariant API remains unchanged. These are the actual rank-three
forms diag(1,ε,ε), linear in the first slot, with their affine restriction and
representative-scaling laws. This separation introduces no new geometric axioms.
-/

noncomputable section
namespace Concise.HermitianCycles

abbrev Homogeneous := Fin 3 → ℂ
abbrev Affine := Fin 2 → ℂ

def signedHermitian (compact : Bool) (z w : Homogeneous) : ℂ :=
  z 0 * star (w 0) + (if compact then 1 else -1) *
    (z 1 * star (w 1) + z 2 * star (w 2))

def affineLift (u : Affine) : Homogeneous := ![1, u 0, u 1]

def signedDenominator (compact : Bool) (u v : Affine) : ℂ :=
  1 + (if compact then 1 else -1) *
    Drk.FPL.KernelJetCarrier.overlap u v

theorem affine_pairing (compact : Bool) (u v : Affine) :
    signedHermitian compact (affineLift u) (affineLift v) =
      signedDenominator compact u v := by
  simp [signedHermitian, affineLift, signedDenominator,
    Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two]

theorem signedHermitian_smul (compact : Bool) (a b : ℂ) (z w : Homogeneous) :
    signedHermitian compact (a • z) (b • w) =
      a * star b * signedHermitian compact z w := by
  cases compact <;> simp [signedHermitian, Pi.smul_apply, smul_eq_mul, star_mul] <;> ring

theorem signedHermitian_swap (compact : Bool) (z w : Homogeneous) :
    signedHermitian compact w z = star (signedHermitian compact z w) := by
  cases compact <;> simp [signedHermitian, star_add, star_mul]

end Concise.HermitianCycles
