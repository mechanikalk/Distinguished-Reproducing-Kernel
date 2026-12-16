import Drk.Papers.Logicality.History

/-!
Admission is reflected by the ACTUAL whole-state evaluator, even on candidates
not assumed admitted. This is a necessary construction-level part of the
no-promotion problem. It is not an arithmetized internal unprovability theorem.
The input frame is recovered from the produced frame, and the input kernel
from the same invertible return. No admission filter, new action, semantic
valuation or logical-status field is introduced; all content remains present.
-/

noncomputable section
namespace Drk.Logicality.Datum

open Matrix Drk.FPL.CarriedAnchorFrame Drk.FPL.CommutatorSelection
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport

theorem generator_direction (δ : ℂ) (v : Fin 2 → ℂ) :
    (tangentGenerator v (companion δ v)).mulVec v =
      -((∑ i, Complex.normSq (v i) : ℝ) : ℂ) • companion δ v := by
  have ho := congrArg star (companion_orthogonal δ v)
  have hz : (∑ i, star (companion δ v i) * v i) = 0 := by
    simpa only [star_sum, StarMul.star_mul, star_star, star_zero, mul_comm] using ho
  have hn : (∑ i, star (v i) * v i) = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [tangentGenerator_eq_pairBlock, pairBlock_mulVec, hz, hn]
  simp only [zero_smul, zero_sub, neg_smul]

/-- Off-domain calculation for the same carried generator. Together with the
unchanged phase, this recovers unit input length from unit output length. -/
theorem successor_direction_normSq (D : Datum) (s : D.State) :
    (∑ i, Complex.normSq ((D.successor s).direction i)) =
      Complex.normSq s.phase * (∑ i, Complex.normSq (s.direction i)) ^ 3 := by
  change (∑ i, Complex.normSq
    (((tangentGenerator s.direction (companion s.phase s.direction)).mulVec s.direction) i)) = _
  rw [generator_direction]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_neg,
    Complex.normSq_ofReal, ← Finset.mul_sum]
  simp only [companion, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_neg, map_mul, Complex.star_def, Complex.normSq_conj]
  ring

/-- The existing frame criterion is both preserved and reflected by the actual
successor. Reflection does not assume input admission or a unit input frame. -/
theorem successor_validFrame_iff (D : Datum) (s : D.State) :
    ValidFrame (D.successor s) ↔ ValidFrame s := by
  have hp : (D.successor s).phase = s.phase := rfl
  constructor
  · intro h
    have hd : ‖s.phase‖ = 1 := hp ▸ h.1
    have hn : Complex.normSq s.phase = 1 := by
      rw [Complex.normSq_eq_norm_sq, hd]; norm_num
    have hc := D.successor_direction_normSq s
    rw [h.2, hn, one_mul] at hc
    have hunit : ∑ i, Complex.normSq (s.direction i) = 1 := by
      nlinarith [sq_nonneg ((∑ i, Complex.normSq (s.direction i)) + 1 / 2)]
    exact ⟨hd, hunit⟩
  · intro h
    refine ⟨by simpa only [hp] using h.1, ?_⟩
    rw [D.successor_direction_normSq, h.2, one_pow, mul_one,
      Complex.normSq_eq_norm_sq, h.1]
    norm_num

/-- No input admission is assumed. An admitted computed successor forces the
input to carry the same selected kernel, recovered by the same unitary return. -/
-- Review role: MAIN | Logicality.Datum.successor_admissible_iff
theorem successor_admissible_iff (D : Datum) (s : D.State) :
    D.Admissible (D.successor s) ↔ D.Admissible s := by
  constructor
  · intro ht
    have hgt := (D.admissible_iff _).mp ht
    have hf := (D.successor_validFrame_iff s).mp hgt.2
    have hU := sharedReturn_unitary s.phase s.direction hf.1 hf.2
    have hU' := mul_eq_one_comm.mp hU
    apply (D.admissible_iff s).mpr
    refine ⟨?_, hf⟩
    funext z w
    have hk := congrFun (congrFun hgt.1
      ((sharedReturn s.phase s.direction).conjTranspose.mulVec z))
      ((sharedReturn s.phase s.direction).conjTranspose.mulVec w)
    change s.kernelIn
      ((sharedReturn s.phase s.direction).mulVec
        ((sharedReturn s.phase s.direction).conjTranspose.mulVec z))
      ((sharedReturn s.phase s.direction).mulVec
        ((sharedReturn s.phase s.direction).conjTranspose.mulVec w)) = _ at hk
    rw [mulVec_mulVec, mulVec_mulVec, hU', one_mulVec, one_mulVec] at hk
    exact hk.trans (kernel_unitary_invariant D.compact 3
      (sharedReturn s.phase s.direction).conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using hU') z w)
  · intro hs
    exact (D.successor_event hs |> D.event_endpoints).2

/-- Iterating the actual evaluator cannot manufacture admission. This quantifies
over every whole candidate state, with no assumption that it already closes. -/
-- Review role: MAIN | Logicality.Datum.orbit_admissible_iff
theorem orbit_admissible_iff (D : Datum) (s : D.State) (n : ℕ) :
    D.Admissible (D.orbit n s) ↔ D.Admissible s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [orbit, Function.iterate_succ_apply'] using
      (D.successor_admissible_iff (D.orbit n s)).trans ih

/-- Missing admission is not assumed from missing evidence: the negated
propositions themselves are proved equivalent for the actual history. -/
theorem orbit_admissionFailure_iff (D : Datum) (s : D.State) (n : ℕ) :
    D.AdmissionFailure (D.orbit n s) ↔ D.AdmissionFailure s :=
  not_congr (D.orbit_admissible_iff s n)

/-- Reproductive standing at any actual stage is exactly the original standing. -/
theorem orbit_reproduces_iff (D : Datum) (s : D.State) (n : ℕ) :
    D.Reproduces (D.orbit n s) ↔ D.Reproduces s := by
  rw [← D.admissible_iff_reproduces, D.orbit_admissible_iff,
    D.admissible_iff_reproduces]

end Drk.Logicality.Datum
