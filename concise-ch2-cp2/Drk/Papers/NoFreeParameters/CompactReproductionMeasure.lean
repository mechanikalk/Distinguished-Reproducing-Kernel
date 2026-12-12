import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-!
Finiteness of the SAME sampling measure on a compact base is a consequence
of an integrable, continuous family of detecting section energies. No
single section is required to detect every point. A finite open subcover
and a compact minimum supply a positive lower bound for a finite sum.

The norm-squared specializations retain the entire normed value space;
they do not select a complex scalar or a real component. Reproduction must
supply the displayed energy integrability for the actual maintained kernel.
This module does not identify a candidate kernel, assume a finite carrier,
or assert compactness for a noncompact chart.
-/

noncomputable section
namespace Drk.FPL.CompactReproductionMeasure

open MeasureTheory Set
open scoped BigOperators

variable {X P : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Pointwise detection on a compact base has a finite detecting subfamily. -/
-- Review role: MAIN | CompactReproductionMeasure.finite_detecting_family
theorem finite_detecting_family (f : P → X → ℝ)
    (hcont : ∀ p, Continuous (f p))
    (hnonneg : ∀ p x, 0 ≤ f p x)
    (hdetect : ∀ x, ∃ p, 0 < f p x) :
    ∃ s : Finset P, ∀ x, 0 < ∑ p ∈ s, f p x := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => {x | 0 < f p x})
    (fun p => isOpen_lt continuous_const (hcont p)) (by
      intro x _
      obtain ⟨p, hp⟩ := hdetect x
      exact mem_iUnion.mpr ⟨p, hp⟩)
  refine ⟨s, fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact lt_of_lt_of_le hpx (Finset.single_le_sum (fun q _ => hnonneg q x) hp)

/-- The finite energy sum has a uniform positive lower bound, including
the empty-base case without an artificial nonemptiness assumption. -/
-- Review role: MAIN | CompactReproductionMeasure.uniform_energy_lower_bound
theorem uniform_energy_lower_bound (f : P → X → ℝ)
    (hcont : ∀ p, Continuous (f p))
    (hnonneg : ∀ p x, 0 ≤ f p x)
    (hdetect : ∀ x, ∃ p, 0 < f p x) :
    ∃ s : Finset P, ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ ∑ p ∈ s, f p x := by
  obtain ⟨s, hs⟩ := finite_detecting_family f hcont hnonneg hdetect
  have hc : Continuous (fun x => ∑ p ∈ s, f p x) :=
    continuous_finset_sum s (fun p _ => hcont p)
  obtain ⟨c, hcp, hcl⟩ := isCompact_univ.exists_forall_le'
    hc.continuousOn (fun x _ => hs x)
  exact ⟨s, c, hcp, fun x => hcl x (mem_univ x)⟩

variable [MeasurableSpace X]

/-- Every detecting section energy is integrable under the SAME measure;
compactness then forces this measure to be finite. No Radon, Borel-space,
or a priori finite-measure assumption is used. -/
-- Review role: MAIN | CompactReproductionMeasure.finite_of_detecting_energies
theorem finite_of_detecting_energies (μ : Measure X) (f : P → X → ℝ)
    (hcont : ∀ p, Continuous (f p))
    (hnonneg : ∀ p x, 0 ≤ f p x)
    (hdetect : ∀ x, ∃ p, 0 < f p x)
    (hInt : ∀ p, Integrable (f p) μ) : IsFiniteMeasure μ := by
  obtain ⟨s, c, hc, hbound⟩ := uniform_energy_lower_bound f hcont hnonneg hdetect
  have hi : Integrable (fun x => ∑ p ∈ s, f p x) μ :=
    integrable_finset_sum s (fun p _ => hInt p)
  have hconst : Integrable (fun _ : X => c) μ := hi.mono' aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_pos hc] using hbound x))
  exact (integrable_const_iff_isFiniteMeasure hc.ne').mp hconst

/-- Full norm-squared section energies furnish the detecting family. The
value space need not be complex or finite dimensional. -/
-- Review role: MAIN | CompactReproductionMeasure.finite_of_section_norms
theorem finite_of_section_norms {V : Type*} [NormedAddCommGroup V]
    (μ : Measure X) (sectionValue : P → X → V)
    (hcont : ∀ p, Continuous (sectionValue p))
    (hdetect : ∀ x, ∃ p, sectionValue p x ≠ 0)
    (hInt : ∀ p, Integrable (fun x => ‖sectionValue p x‖ ^ 2) μ) :
    IsFiniteMeasure μ := by
  apply finite_of_detecting_energies μ (fun p x => ‖sectionValue p x‖ ^ 2)
    (fun p => (hcont p).norm.pow 2) (fun _ _ => sq_nonneg _) _ hInt
  intro x
  obtain ⟨p, hp⟩ := hdetect x
  exact ⟨p, sq_pos_of_pos (norm_pos_iff.mpr hp)⟩

/-- A nonzero diagonal supplies pointwise detection using the actual
kernel section at each base point, rather than one globally nonzero section. -/
-- Review role: MAIN | CompactReproductionMeasure.finite_of_kernel_diagonal
theorem finite_of_kernel_diagonal {V : Type*} [NormedAddCommGroup V]
    (μ : Measure X) (K : X → X → V)
    (hcont : ∀ p, Continuous (K p))
    (hdiag : ∀ x, K x x ≠ 0)
    (hInt : ∀ p, Integrable (fun x => ‖K p x‖ ^ 2) μ) : IsFiniteMeasure μ :=
  finite_of_section_norms μ K hcont (fun x => ⟨x, hdiag x⟩) hInt

end Drk.FPL.CompactReproductionMeasure
