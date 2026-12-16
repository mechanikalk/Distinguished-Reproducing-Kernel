import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The two-dimensional complex LABEL chart is not the dimension of its kernel
SECTION span. For the actual signed degree-three kernels, the origin and two
half-axis labels give three linearly independent section functions. Their
three-by-three evaluation Gram matrix has a strictly positive determinant.

Every label and evaluation point lies inside the unit ball. Independence is
also proved after restricting the functions to that ball, so the noncompact
calculation never requires RKHS membership or analytic behavior outside the
valid chart domain. This finite diagnostic is neither a full reproductive
candidate nor a claim that the full section space has dimension three. It
only rules out identifying its dimension with the two label coordinates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelSectionCarrierAudit

open Matrix KernelJetCarrier

/-- The two-coordinate label chart in this diagnostic. -/
-- Review role: SUPPORT | KernelSectionCarrierAudit.Vec
abbrev Vec := Fin 2 → ℂ

/-- Three interior labels: origin, half of the first axis, half of the second. -/
-- Review role: SUPPORT | KernelSectionCarrierAudit.probe
def probe : Fin 3 → Vec := ![![0, 0], ![1 / 2, 0], ![0, 1 / 2]]

/-- Values of the actual degree-three sections at the same three labels. -/
-- Review role: SUPPORT | KernelSectionCarrierAudit.sampleGram
def sampleGram (compact : Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => kernel compact 3 (probe i) (probe j)

/-- All three labels are strictly inside the standard complex unit ball. -/
-- Review role: BRIDGE | KernelSectionCarrierAudit.probes_inside_ball
theorem probes_inside_ball (i : Fin 3) :
    ∑ j, Complex.normSq (probe i j) < 1 := by
  fin_cases i <;> norm_num [probe, Fin.sum_univ_two, Complex.normSq_apply]

/-- Exact compact and noncompact evaluation, with no kernel rescaling. -/
-- Review role: MAIN | KernelSectionCarrierAudit.sampleGram_eq
theorem sampleGram_eq (compact : Bool) :
    sampleGram compact =
      !![1, 1, 1;
         1, (if compact then 125 / 64 else 64 / 27), 1;
         1, 1, (if compact then 125 / 64 else 64 / 27)] := by
  cases compact <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sampleGram, kernel, overlap, probe, Fin.sum_univ_two, Complex.star_def,
      map_ofNat]

/-- The exact Gram determinants are positive real rational numbers. -/
-- Review role: BRIDGE | KernelSectionCarrierAudit.sampleGram_det
theorem sampleGram_det (compact : Bool) :
    (sampleGram compact).det = if compact then (3721 / 4096 : ℂ) else 1369 / 729 := by
  rw [sampleGram_eq]
  cases compact <;> norm_num [Matrix.det_fin_three, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Positivity is stated on the real part because the kernel matrix has
complex entries. In particular its determinant is nonzero. -/
-- Review role: MAIN | KernelSectionCarrierAudit.sampleGram_det_re_pos
theorem sampleGram_det_re_pos (compact : Bool) :
    0 < (sampleGram compact).det.re := by
  rw [sampleGram_det]
  cases compact <;> norm_num

/-- The actual section functions on the two-coordinate chart already
contain three independent vectors. Evaluation at three points witnesses
independence, without choosing an RKHS norm or completing the span. -/
-- Review role: MAIN | KernelSectionCarrierAudit.sections_linearIndependent
theorem sections_linearIndependent (compact : Bool) :
    LinearIndependent ℂ (fun i : Fin 3 => kernelSection compact 3 (probe i)) := by
  apply LinearIndependent.of_comp
    (LinearMap.pi (fun i : Fin 3 => LinearMap.proj (probe i)))
  change LinearIndependent ℂ (sampleGram compact).col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  intro h
  have hp := sampleGram_det_re_pos compact
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

/-- The same independence holds on the genuine interior unit ball. Thus
the noncompact example does not rely on the totalized formula at poles or
outside the geometric domain. -/
-- Review role: MAIN | KernelSectionCarrierAudit.ball_sections_linearIndependent
theorem ball_sections_linearIndependent (compact : Bool) :
    LinearIndependent ℂ (fun i : Fin 3 =>
      fun z : {z : Vec // ∑ j, Complex.normSq (z j) < 1} =>
        kernelSection compact 3 (probe i) z.val) := by
  apply LinearIndependent.of_comp
    (LinearMap.pi (fun i : Fin 3 =>
      LinearMap.proj (⟨probe i, probes_inside_ball i⟩ :
        {z : Vec // ∑ j, Complex.normSq (z j) < 1})))
  change LinearIndependent ℂ (sampleGram compact).col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  intro h
  have hp := sampleGram_det_re_pos compact
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

end Drk.FPL.KernelSectionCarrierAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
