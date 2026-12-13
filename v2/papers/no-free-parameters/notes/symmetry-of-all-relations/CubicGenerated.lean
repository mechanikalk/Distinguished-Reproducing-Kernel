import Drk.Papers.NoFreeParameters.CompactCubicCoherentSymbols

/-!
Generation on the actual compact complex cubic carrier. Kernel dyads span
the full operator algebra. Even the ten previously verified interior probes
generate that same algebra. The proof uses the carrier metric of the kernel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicGenerated

open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols KernelJetCarrier
open scoped InnerProductSpace

def dyadSpan {ι : Type} (v : ι → sectionSpace) : Submodule ℂ Operators :=
  Submodule.span ℂ (Set.range fun p : ι × ι => rankOne (v p.1) (v p.2))

def generated : Submodule ℂ Operators := dyadSpan kernelVector

def interiorProbes : Submodule ℂ Operators :=
  dyadSpan (fun i => kernelVector (probe i))

private theorem right_span {ι : Type} (v : ι → sectionSpace) (i : ι)
    (g : sectionSpace) (hg : g ∈ Submodule.span ℂ (Set.range v)) :
    rankOne (v i) g ∈ dyadSpan v := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨j,rfl⟩ := h
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  | zero =>
    have h : rankOne (v i) 0 = 0 := by
      apply LinearMap.ext
      intro x
      simp [rankOne]
    rw [h]
    exact Submodule.zero_mem _
  | add g h _ _ a b =>
    have eq : rankOne (v i) (g+h) = rankOne (v i) g + rankOne (v i) h := by
      apply LinearMap.ext
      intro x
      simp [rankOne,inner_add_left,add_smul]
    rw [eq]
    exact Submodule.add_mem _ a b
  | smul c g _ a =>
    have eq : rankOne (v i) (c • g) = (starRingEnd ℂ) c • rankOne (v i) g := by
      apply LinearMap.ext
      intro x
      simp [rankOne,inner_smul_left,mul_smul]
    rw [eq]
    exact Submodule.smul_mem _ _ a

theorem rankOne_mem_of_span {ι : Type} (v : ι → sectionSpace)
    (span : Submodule.span ℂ (Set.range v) = ⊤) (f g : sectionSpace) :
    rankOne f g ∈ dyadSpan v := by
  have hf : f ∈ Submodule.span ℂ (Set.range v) := span ▸ Submodule.mem_top
  have hg : g ∈ Submodule.span ℂ (Set.range v) := span ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact right_span v i g hg
  | zero =>
    have h : rankOne 0 g = 0 := by
      apply LinearMap.ext
      intro x
      simp [rankOne]
    rw [h]
    exact Submodule.zero_mem _
  | add f h _ _ a b =>
    have eq : rankOne (f+h) g = rankOne f g + rankOne h g := by
      apply LinearMap.ext
      intro x
      simp [rankOne,smul_add]
    rw [eq]
    exact Submodule.add_mem _ a b
  | smul c f _ a =>
    have eq : rankOne (c • f) g = c • rankOne f g := by
      apply LinearMap.ext
      intro x
      simp [rankOne,smul_comm c]
    rw [eq]
    exact Submodule.smul_mem _ _ a

theorem labels_span : Submodule.span ℂ (Set.range kernelVector) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff sectionSpace _).mpr
  exact kernel_sections_span_eq

theorem rankOne_mem (f g : sectionSpace) : rankOne f g ∈ generated :=
  rankOne_mem_of_span kernelVector labels_span f g

/-- Expand an arbitrary operator using an orthonormal basis of the already
derived feature space and transport it back to the actual sections. -/
theorem dyadSpan_eq_top {ι : Type} (v : ι → sectionSpace)
    (span : Submodule.span ℂ (Set.range v) = ⊤) : dyadSpan v = ⊤ := by
  let b := EuclideanSpace.basisFun (Fin 10) ℂ
  let u := fun i => carrierFeature.symm (b i)
  apply top_unique
  intro A _
  have expand : A = ∑ i, rankOne (A (u i)) (u i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    have h : x = ∑ i, inner ℂ (carrierFeature (u i)) (carrierFeature x) • u i := by
      apply carrierFeature.injective
      simp only [map_sum,map_smul,u,LinearEquiv.apply_symm_apply]
      exact (b.sum_repr' (carrierFeature x)).symm
    have ha := congrArg A h
    simp only [map_sum,map_smul] at ha
    exact ha
  rw [expand]
  exact Submodule.sum_mem _ fun i _ => rankOne_mem_of_span v span (A (u i)) (u i)

theorem generated_eq_top : generated = ⊤ :=
  dyadSpan_eq_top kernelVector labels_span

theorem all_mem (A : Operators) : A ∈ generated := by
  rw [generated_eq_top]
  exact Submodule.mem_top

/-- All one hundred ordered dyads of the ten probes suffice. -/
theorem probes_eq_top : interiorProbes = ⊤ := by
  apply dyadSpan_eq_top
  apply (Submodule.span_range_subtype_eq_top_iff sectionSpace _).mpr
  exact probe_sections_span_eq

#print axioms rankOne_mem_of_span
#print axioms labels_span
#print axioms rankOne_mem
#print axioms dyadSpan_eq_top
#print axioms generated_eq_top
#print axioms all_mem
#print axioms probes_eq_top
end Drk.FPL.CubicGenerated
