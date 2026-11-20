import Drk.Papers.NoFreeParameters.CompactCubicSections

/-! Literal PDF Definition 2.1 versus the established compact section kernel.
The witnesses lie inside the affine unit ball. No reinterpretation of the
PDF's inverse cubic as the positive cubic is made implicitly. -/
noncomputable section
namespace Particles.KernelAudit
open Drk.FPL.KernelJetCarrier Matrix
abbrev Vec := Fin 2 → ℂ

def literalCompact (z w : Vec) : ℂ := ((1 + overlap z w)^3)⁻¹
def witness : Vec := ![1/2, 0]

theorem compact_representatives_differ :
    literalCompact witness witness = (64/125 : ℂ) ∧
    kernel true 3 witness witness = (125/64 : ℂ) := by
  norm_num [literalCompact, kernel, witness, overlap, Fin.sum_univ_succ, map_ofNat]

/-- A negative quadratic form of the two-point Gram matrix at 0 and witness.
Thus the literal inverse cubic cannot be a positive scalar RKHS kernel. -/
theorem literal_compact_negative_gram :
    (literalCompact 0 0 + literalCompact witness witness -
      literalCompact 0 witness - literalCompact witness 0).re = -(61/125 : ℝ) := by
  have h : literalCompact witness witness = (64/125 : ℂ) :=
    compact_representatives_differ.1
  rw [h]
  norm_num [literalCompact, witness, overlap, Fin.sum_univ_succ, map_ofNat]

theorem literal_compact_gram_not_nonnegative :
    ¬ 0 ≤ (literalCompact 0 0 + literalCompact witness witness -
      literalCompact 0 witness - literalCompact witness 0).re := by
  rw [literal_compact_negative_gram]
  norm_num

end Particles.KernelAudit
