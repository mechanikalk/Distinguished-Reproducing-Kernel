import Drk.Papers.NoFreeParameters.BackwardReturnSelection
import Drk.Papers.NoFreeParameters.CH2LieCommutators

/-!
Connect the existing common geometric phase to the same first kernel jets.
Its common real two-term coefficients and its carrier quadratic are calculated,
not supplied. These identities hold in every finite complex dimension.

The generator is central multiplication by i. In CH2 the existing Lie
calculation identifies it with the action of Z, which is a SUM of two
displacement brackets. It is not identified with one fixed displacement-pair
generator. No whole-state action is introduced or identified with this flow.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CommonPhaseReturn

open KernelJetCarrier KernelJetGenerator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the existing common geometric phase generator. -/
def centralGenerator : Matrix n n ℂ := Complex.I • 1

@[simp] theorem centralGenerator_mulVec (v : n → ℂ) :
    (centralGenerator (n := n)).mulVec v = Complex.I • v := by
  simp [centralGenerator, Matrix.smul_mulVec]

omit [Fintype n] in
/-- One pair of real coefficients describes the phase on every carrier vector. -/
-- Review role: BRIDGE | CommonPhaseReturn.scalarMatrix_twoTerm
theorem scalarMatrix_twoTerm (c : ℂ) :
    c • (1 : Matrix n n ℂ) =
      BackwardReturnSelection.twoTerm centralGenerator c.re c.im := by
  symm
  unfold BackwardReturnSelection.twoTerm centralGenerator
  rw [smul_smul, ← add_smul, Complex.re_add_im]

/-- The requested common-coefficient formula follows for the actual first
jets of the common-phase geometric action. The jet map is real-linear. -/
-- Review role: BRIDGE | CommonPhaseReturn.jet_common_response
theorem jet_common_response (p : ℕ) (c : ℂ) (v : n → ℂ) :
    KernelSectionTransport.pullback (c • (1 : Matrix n n ℂ)) (jet p v) =
      c.re • jet p v + c.im • generator centralGenerator (jet p v) := by
  rw [scalarMatrix_twoTerm]
  exact BackwardReturnSelection.twoTerm_jet p centralGenerator c.re c.im v

/-- A unit common phase gives exact Gram return on the complete carrier. -/
-- Review role: SUPPORT | CommonPhaseReturn.scalarMatrix_unitary
theorem scalarMatrix_unitary (c : ℂ) (hc : star c * c = 1) :
    (c • (1 : Matrix n n ℂ)).conjTranspose * (c • (1 : Matrix n n ℂ)) = 1 := by
  have hc' : c * star c = 1 := (mul_comm c (star c)).trans hc
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, hc', one_smul]

/-- Exact preservation of either canonical chart kernel under this same phase. -/
-- Review role: BRIDGE | CommonPhaseReturn.kernel_common_return
theorem kernel_common_return (compact : Bool) (p : ℕ)
    (c : ℂ) (hc : star c * c = 1) (z w : n → ℂ) :
    kernel compact p ((c • (1 : Matrix n n ℂ)).mulVec z)
      ((c • (1 : Matrix n n ℂ)).mulVec w) = kernel compact p z w :=
  KernelSectionTransport.kernel_unitary_invariant compact p _
    (scalarMatrix_unitary c hc) z w

/-- The common-phase quadratic holds in every finite complex dimension. -/
-- Review role: SUPPORT | CommonPhaseReturn.central_square
theorem central_square :
    (centralGenerator (n := n)) * centralGenerator = -(1 : Matrix n n ℂ) := by
  simp [centralGenerator, smul_smul, Complex.I_mul_I]

/-- The same quadratic is computed on all first jets, without imposing it
on the full section space or using a dimension selection result. -/
-- Review role: BRIDGE | CommonPhaseReturn.central_jet_quadratic
theorem central_jet_quadratic (p : ℕ) (v : n → ℂ) :
    generator centralGenerator (generator centralGenerator (jet p v)) =
      (-1 : ℝ) • jet p v := by
  rw [generator_intertwines_jet, generator_intertwines_jet,
    Matrix.mulVec_mulVec, central_square, Matrix.neg_mulVec, Matrix.one_mulVec]
  change jetMap p (-v) = (-1 : ℝ) • jetMap p v
  simp only [map_neg, neg_one_smul]

/-- In CH2 this is precisely the existing central Z action, whose source
is the proved sum of displacement commutators, not a new generator. -/
-- Review role: BRIDGE | CommonPhaseReturn.central_ch2_is_ad_Z
theorem central_ch2_is_ad_Z (v : Fin 2 → ℂ) :
    CH2LieCommutators.X ((centralGenerator (n := Fin 2)).mulVec v) =
      ⁅CH2LieCommutators.Z, CH2LieCommutators.X v⁆ := by
  rw [centralGenerator_mulVec]
  exact (CH2LieCommutators.Z_tangent_action v).symm

end Drk.FPL.CommonPhaseReturn
