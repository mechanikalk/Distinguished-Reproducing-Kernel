import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option linter.unnecessarySeqFocus false
namespace Drk.Audit.SpectralRank
open LinearMap
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

def positiveProjector (Q : Module.End ℂ E) : Module.End ℂ E :=
  (1/2 : ℂ) • (1 - Complex.I • Q)

omit [FiniteDimensional ℂ E] in
theorem positiveProjector_idempotent (Q : Module.End ℂ E) (hq : Q * Q = -1) :
    IsIdempotentElem (positiveProjector Q) := by
  change positiveProjector Q * positiveProjector Q = positiveProjector Q
  unfold positiveProjector
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub,
    one_mul, mul_one, hq, smul_neg]
  match_scalars <;> ring_nf <;> norm_num

theorem positiveProjector_trace (Q : Module.End ℂ E) (ht : LinearMap.trace ℂ E Q = 0) :
    LinearMap.trace ℂ E (positiveProjector Q) = (Module.finrank ℂ E : ℂ) / 2 := by
  simp [positiveProjector, ht, div_eq_mul_inv, mul_comm]

theorem dimension_twice_projector_rank (Q : Module.End ℂ E)
    (hq : Q * Q = -1) (ht : LinearMap.trace ℂ E Q = 0) :
    Module.finrank ℂ E = 2 * Module.finrank ℂ (LinearMap.range (positiveProjector Q)) := by
  have hp := (positiveProjector_idempotent Q hq).isProj_range.trace
  rw [positiveProjector_trace Q ht] at hp
  have h : (Module.finrank ℂ E : ℂ) = 2 * (Module.finrank ℂ (LinearMap.range (positiveProjector Q)) : ℂ) := by
    linear_combination 2 * hp
  exact_mod_cast h

theorem dimension_two_of_rank_one (Q : Module.End ℂ E)
    (hq : Q * Q = -1) (ht : LinearMap.trace ℂ E Q = 0)
    (hrank : Module.finrank ℂ (LinearMap.range (positiveProjector Q)) = 1) :
    Module.finrank ℂ E = 2 := by
  rw [dimension_twice_projector_rank Q hq ht, hrank]

#print axioms positiveProjector_idempotent
#print axioms positiveProjector_trace
#print axioms dimension_twice_projector_rank
#print axioms dimension_two_of_rank_one
end Drk.Audit.SpectralRank
