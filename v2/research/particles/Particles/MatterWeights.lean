import Particles.MatterDecomposition
import Particles.TensorCharge

/-! Computed central weights of the content representation. These are circle
characters of actual homogeneous section blocks, not electric charges. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterWeights
open Particles.UnitaryTools Particles.MatterRepresentation Particles.MatterDecomposition
open Drk.FPL.CompactCubicSections

/-- Scalar frame transport acts contragrediently on degree-d section content. -/
theorem scalar_coeffTransport (z : Circle) (d : Fin 4) (c : Coeff) (hc : Supported d c) :
    coeffTransport (scalar FrameIndex z) c = (star (z : ℂ)) ^ d.val • c := by
  apply synthesis_injective
  funext v
  rw [synthesis_transport]
  have h := (supported_iff_homogeneous d c).mp hc (star (z : ℂ)) v
  simpa only [scalar_val, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, Pi.smul_apply, smul_eq_mul] using h

theorem scalar_blockTransport (z : Circle) (d : Fin 4) (c : Block d) :
    blockTransport (scalar FrameIndex z) d c = (star (z : ℂ)) ^ d.val • c := by
  apply includeBlock_injective d
  rw [include_blockTransport, scalar_coeffTransport z d _ (include_supported d c), map_smul]

/-- The full covering action on existing content ignores its SU(3) component. -/
theorem covering_action (x : RankPairQuotient.Cover) (f : Matter) :
    coveringRepresentation x f =
      transport (scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val) f := rfl

theorem covering_color_trivial (A : SU CarrierIndex) (f : Matter) :
    coveringRepresentation (A, 1, 1) f = f := by
  rw [covering_action]
  change frameRepresentation (scalar FrameIndex (1 ^ 3) * 1) f = f
  simp only [one_pow, map_one, one_mul]
  rfl

/-- Restriction to a homogeneous block gives its derived integer circle weight.
This is the determinant-equality covering convention used by the actual action. -/
theorem covering_block_action (x : RankPairQuotient.Cover) (f : Matter) (d : Fin 4) :
    decomposition (coveringRepresentation x f) d =
      (star (x.2.2 : ℂ)) ^ (3 * d.val) •
        blockTransport x.2.1.val d (decomposition f d) := by
  rw [covering_action, decomposition_equivariant]
  change blockTransport (scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val) d _ = _
  rw [blockTransport_mul, scalar_blockTransport]
  simp [← pow_mul]

def integerWeight (d : Fin 4) : ℤ := -3 * d.val

theorem circle_weight (z : Circle) (d : Fin 4) :
    (star (z : ℂ)) ^ (3 * d.val) = (z : ℂ) ^ integerWeight d := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow]
  have he : integerWeight d = -((3 * d.val : ℕ) : ℤ) := by
    dsimp [integerWeight]
    ring
  rw [he, zpow_neg, zpow_natCast]

theorem integer_weights : (fun d : Fin 4 => integerWeight d) = ![0, -3, -6, -9] := by
  funext d
  fin_cases d <;> rfl

/-- The actual parity and weight automatically satisfy the existing descent test. -/
theorem weight_descent (d : Fin 4) :
    Particles.ChargeArithmetic.centralCongruence 0 d.val (integerWeight d) := by
  simp [Particles.ChargeArithmetic.centralCongruence, integerWeight]

end Particles.MatterWeights
