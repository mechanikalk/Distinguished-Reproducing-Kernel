import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite Hilbert-feature Gram remainder, outside the active Drk import graph.
The feature span, normal equations, Gram quadratic form and projection all
use the same inner product. No Fourier independence, quantitative Gram
bound, arithmetic trace identity or zero-counting consequence is assumed
implicitly. Dependent feature families are allowed; coefficient solutions
need not be unique, but the projected vector and remainder are unique.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.Exploration.GramRemainder

open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def synthesis (f : ι → E) (c : ι → ℂ) : E := ∑ i, c i • f i

abbrev featureSpan (f : ι → E) : Submodule ℂ E := Submodule.span ℂ (Set.range f)

instance featureSpan_finiteDimensional (f : ι → E) :
    FiniteDimensional ℂ (featureSpan f) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range f)

def gram (f : ι → E) (i j : ι) : ℂ := inner ℂ (f i) (f j)

def gramQuadratic (f : ι → E) (c : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, star (c i) * gram f i j * c j).re

def NormalEquations (f : ι → E) (h : E) (c : ι → ℂ) : Prop :=
  ∀ i, ∑ j, gram f i j * c j = inner ℂ (f i) h

theorem synthesis_mem_span (f : ι → E) (c : ι → ℂ) :
    synthesis f c ∈ featureSpan f :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, rfl⟩

theorem synthesis_sub (f : ι → E) (c d : ι → ℂ) :
    synthesis f (c - d) = synthesis f c - synthesis f d := by
  simp [synthesis, sub_smul, Finset.sum_sub_distrib]

theorem gramQuadratic_eq_norm_sq (f : ι → E) (c : ι → ℂ) :
    gramQuadratic f c = ‖synthesis f c‖ ^ 2 := by
  have hi : inner ℂ (synthesis f c) (synthesis f c) =
      ∑ i, ∑ j, star (c i) * gram f i j * c j := by
    change inner ℂ (∑ i, c i • f i) (synthesis f c) = _
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left]
    change star (c i) * inner ℂ (f i) (∑ j, c j • f j) = _
    rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right]
    unfold gram
    ring
  calc
    gramQuadratic f c = (inner ℂ (synthesis f c) (synthesis f c)).re := by
      rw [hi]; rfl
    _ = ‖synthesis f c‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem normalEquations_iff_generator_orthogonal (f : ι → E) (h : E) (c : ι → ℂ) :
    NormalEquations f h c ↔ ∀ i, inner ℂ (f i) (h - synthesis f c) = 0 := by
  simp only [NormalEquations, synthesis, inner_sub_right, inner_sum, inner_smul_right,
    sub_eq_zero]
  simp only [gram, mul_comm]
  exact forall_congr' fun _ => eq_comm

theorem NormalEquations.residual_mem_orthogonal {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) : h - synthesis f c ∈ (featureSpan f)ᗮ := by
  have hgen := (normalEquations_iff_generator_orthogonal f h c).mp hc
  intro w hw
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [← hd, sum_inner]
  simp [inner_smul_left, hgen]

theorem NormalEquations.projection_eq {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) : (featureSpan f).starProjection h = synthesis f c :=
  Submodule.eq_starProjection_of_mem_orthogonal (synthesis_mem_span f c)
    hc.residual_mem_orthogonal

/-- Finite feature families admit normal-equation solutions, without linear
independence or invertibility of the Gram matrix. -/
theorem exists_normalEquations (f : ι → E) (h : E) : ∃ c, NormalEquations f h c := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((featureSpan f).starProjection_apply_mem h)
  refine ⟨c, (normalEquations_iff_generator_orthogonal f h c).mpr ?_⟩
  intro i
  have hi : f i ∈ featureSpan f := Submodule.subset_span (Set.mem_range_self i)
  change inner ℂ (f i) (h - ∑ j, c j • f j) = 0
  rw [hc]
  exact Submodule.inner_right_of_mem_orthogonal hi
    ((featureSpan f).sub_starProjection_mem_orthogonal h)

/-- The exact completed square for every competitor coefficient vector. -/
theorem NormalEquations.completion_square {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) (d : ι → ℂ) :
    ‖h - synthesis f d‖ ^ 2 =
      ‖h - synthesis f c‖ ^ 2 + gramQuadratic f (c - d) := by
  rw [gramQuadratic_eq_norm_sq, synthesis_sub]
  have horth : inner ℂ (h - synthesis f c) (synthesis f c - synthesis f d) = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      ((featureSpan f).sub_mem (synthesis_mem_span f c) (synthesis_mem_span f d))
      hc.residual_mem_orthogonal
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (h - synthesis f c) (synthesis f c - synthesis f d) horth
  simpa only [sub_add_sub_cancel, pow_two] using hp

theorem NormalEquations.minimal {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) (d : ι → ℂ) :
    ‖h - synthesis f c‖ ^ 2 ≤ ‖h - synthesis f d‖ ^ 2 := by
  rw [hc.completion_square d, gramQuadratic_eq_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The Schur-complement value expressed using a solution of Gc=b.
For an invertible Gram matrix, the solution can be supplied as G⁻¹b. -/
theorem NormalEquations.schur_value {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) :
    ‖h - synthesis f c‖ ^ 2 =
      ‖h‖ ^ 2 - (∑ i, star (c i) * inner ℂ (f i) h).re := by
  have horth := Submodule.inner_right_of_mem_orthogonal (synthesis_mem_span f c)
    hc.residual_mem_orthogonal
  rw [inner_sub_right, sub_eq_zero] at horth
  have hcross : (∑ i, star (c i) * inner ℂ (f i) h).re = ‖synthesis f c‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← horth]
    simp [synthesis, sum_inner, inner_smul_left]
  have hp := hc.completion_square 0
  have hz : synthesis f 0 = 0 := by simp [synthesis]
  rw [hz, sub_zero, sub_zero, gramQuadratic_eq_norm_sq] at hp
  rw [hcross]
  linarith

/-- Finite strictness: a feature outside the full comparison span has a
positive projection remainder. This supplies no uniform lower bound. -/
theorem NormalEquations.remainder_pos_iff {f : ι → E} {h : E} {c : ι → ℂ}
    (hc : NormalEquations f h c) :
    0 < ‖h - synthesis f c‖ ^ 2 ↔ h ∉ featureSpan f := by
  constructor
  · intro hpos hmem
    have hr := (featureSpan f).sub_mem hmem (synthesis_mem_span f c)
    have hz : h - synthesis f c = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hr
        hc.residual_mem_orthogonal)
    simp [hz] at hpos
  · intro hnot
    have hne : h - synthesis f c ≠ 0 := by
      intro hz
      exact hnot (sub_eq_zero.mp hz ▸ synthesis_mem_span f c)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- A lower bound for the FULL augmented Gram form controls every
approximation to the distinguished target feature. If every feature is
normalized, `hcoercive` is exactly a normalized Gram coercivity bound.
The theorem does not infer this quantitative bound from independence. -/
theorem augmented_gram_lower_bound (f : ι → E) (h : E) (kappa : ℝ)
    (hkappa : 0 ≤ kappa)
    (hcoercive : ∀ c : Option ι → ℂ,
      kappa * (∑ i, ‖c i‖ ^ 2) ≤ gramQuadratic (fun i : Option ι => i.elim h f) c)
    (d : ι → ℂ) : kappa ≤ ‖h - synthesis f d‖ ^ 2 := by
  let c : Option ι → ℂ := fun i => i.elim 1 (fun j => -d j)
  have hc := hcoercive c
  rw [gramQuadratic_eq_norm_sq] at hc
  have hs : synthesis (fun i : Option ι => i.elim h f) c = h - synthesis f d := by
    simp [synthesis, c, Fintype.sum_option, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hs] at hc
  have hn : (∑ i, ‖c i‖ ^ 2) = 1 + ∑ i, ‖d i‖ ^ 2 := by
    simp [c, Fintype.sum_option]
  rw [hn] at hc
  have hnonneg : 0 ≤ ∑ i, ‖d i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg hkappa hnonneg]

/-- Coercivity of the full augmented Gram matrix bounds the actual
projection leakage onto the span of all comparison features. -/
theorem projection_leakage_of_augmented_gram (f : ι → E) (h : E) (kappa : ℝ)
    (hkappa : 0 ≤ kappa)
    (hcoercive : ∀ c : Option ι → ℂ,
      kappa * (∑ i, ‖c i‖ ^ 2) ≤ gramQuadratic (fun i : Option ι => i.elim h f) c) :
    kappa ≤ ‖h - (featureSpan f).starProjection h‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_normalEquations f h
  rw [hc.projection_eq]
  exact augmented_gram_lower_bound f h kappa hkappa hcoercive c

#print axioms gramQuadratic_eq_norm_sq
#print axioms exists_normalEquations
#print axioms NormalEquations.projection_eq
#print axioms NormalEquations.completion_square
#print axioms NormalEquations.minimal
#print axioms NormalEquations.schur_value
#print axioms NormalEquations.remainder_pos_iff
#print axioms augmented_gram_lower_bound
#print axioms projection_leakage_of_augmented_gram

end Drk.Exploration.GramRemainder
