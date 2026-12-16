import Drk.Papers.NoFreeParameters.CompactCubicTransport

/-!
A bijective exact symmetry of the actual compact cubic scalar kernel induces
an invertible complex-linear action on its entire ten-dimensional section
carrier. The action is constructed by inverse pullback, with span preservation
proved on the actual kernel sections. No Hilbert-space lift or independently
specified finite representation is assumed.

The final obstruction concerns this same unweighted kernel and the same actual
quarter-phase label action. It does not identify a different candidate kernel,
a weighted/projective section action, or an unspecified candidate phase with
that actual action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicKernelLift

open CompactCubicSections CompactCubicTransport KernelJetCarrier
open ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

/-- Exact preservation of the literal compact degree-three scalar kernel. -/
-- Review role: SUPPORT | CompactCubicKernelLift.PreservesKernel
def PreservesKernel (e : Vec ≃ Vec) : Prop :=
  ∀ z w, kernel true 3 (e z) (e w) = kernel true 3 z w

/-- The inverse has the same calculated kernel preservation. -/
-- Review role: BRIDGE | CompactCubicKernelLift.preservesKernel_inverse
theorem preservesKernel_inverse (e : Vec ≃ Vec) (hK : PreservesKernel e) :
    PreservesKernel e.symm := by
  intro z w
  simpa using (hK (e.symm z) (e.symm w)).symm

-- Review role: SUPPORT | CompactCubicKernelLift.functionPullback
def functionPullback (e : Vec ≃ Vec) : (Vec → ℂ) →ₗ[ℂ] (Vec → ℂ) where
  toFun f z := (f : Vec → ℂ) (e.symm z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The section law is computed from exact kernel preservation. -/
-- Review role: MAIN | CompactCubicKernelLift.pullback_section
theorem pullback_section (e : Vec ≃ Vec) (hK : PreservesKernel e) (w : Vec) :
    functionPullback e (kernelSection true 3 w) = kernelSection true 3 (e w) := by
  ext z
  change kernel true 3 (e.symm z) w = kernel true 3 z (e w)
  simpa using (hK (e.symm z) w).symm

private theorem pullback_mem (e : Vec ≃ Vec) (hK : PreservesKernel e)
    {f : Vec → ℂ} (hf : f ∈ sectionSpace) : functionPullback e f ∈ sectionSpace := by
  rw [← kernel_sections_span_eq] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    rw [pullback_section e hK]
    exact Submodule.subset_span ⟨e w, rfl⟩
  | zero => simp
  | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
  | smul a f _ hf => simpa using Submodule.smul_mem _ a hf

/-- Constructed action on the complete derived carrier, not a supplied lift. -/
-- Review role: SUPPORT | CompactCubicKernelLift.lift
def lift (e : Vec ≃ Vec) (hK : PreservesKernel e) : sectionSpace ≃ₗ[ℂ] sectionSpace where
  toFun f := ⟨functionPullback e f, pullback_mem e hK f.property⟩
  invFun f := ⟨functionPullback e.symm f,
    pullback_mem e.symm (preservesKernel_inverse e hK) f.property⟩
  left_inv f := by apply Subtype.ext; funext z; exact congrArg (f : Vec → ℂ) (e.symm_apply_apply z)
  right_inv f := by apply Subtype.ext; funext z; exact congrArg (f : Vec → ℂ) (e.apply_symm_apply z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise identification on every section in the full carrier. -/
-- Review role: BRIDGE | CompactCubicKernelLift.lift_apply
theorem lift_apply (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (f : sectionSpace) (z : Vec) : (lift e hK f : Vec → ℂ) z = (f : Vec → ℂ) (e.symm z) := rfl

-- Review role: SUPPORT | CompactCubicKernelLift.kernelVector
def kernelVector (w : Vec) : sectionSpace :=
  ⟨kernelSection true 3 w,
    kernel_sections_span_eq ▸ Submodule.subset_span (Set.mem_range_self w)⟩

-- Review role: MAIN | CompactCubicKernelLift.lift_section
theorem lift_section (e : Vec ≃ Vec) (hK : PreservesKernel e) (w : Vec) :
    lift e hK (kernelVector w) = kernelVector (e w) := by
  apply Subtype.ext
  exact pullback_section e hK w

/-- Every finite presentation retains its own coefficients under transport. -/
-- Review role: MAIN | CompactCubicKernelLift.lift_finite_expansion
theorem lift_finite_expansion (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (c : Vec →₀ ℂ) :
    lift e hK (Finsupp.linearCombination ℂ kernelVector c) =
      Finsupp.linearCombination ℂ (fun w => kernelVector (e w)) c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    lift_section]

/-- The actual ten interior probe sections determine a linear map on the full
carrier. Their determining property was calculated from the kernel itself. -/
-- Review role: MAIN | CompactCubicKernelLift.linearMap_eq_of_probe_sections
theorem linearMap_eq_of_probe_sections (S T : sectionSpace →ₗ[ℂ] sectionSpace)
    (h : ∀ i, S (kernelVector (probe i)) = T (kernelVector (probe i))) : S = T := by
  apply (Submodule.linearMap_eq_iff_of_eq_span S T probe_sections_span_eq.symm).mpr
  rintro ⟨_, ⟨i, rfl⟩⟩
  exact h i

/-- Agreement at the ten actual probe labels identifies the entire lift. -/
-- Review role: MAIN | CompactCubicKernelLift.lift_eq_of_probe_labels
theorem lift_eq_of_probe_labels (e a : Vec ≃ Vec)
    (he : PreservesKernel e) (ha : PreservesKernel a)
    (h : ∀ i, e (probe i) = a (probe i)) : lift e he = lift a ha := by
  have hmaps := linearMap_eq_of_probe_sections (lift e he).toLinearMap
    (lift a ha).toLinearMap (fun i => by
      change lift e he (kernelVector (probe i)) = lift a ha (kernelVector (probe i))
      rw [lift_section, lift_section, h i])
  apply LinearEquiv.ext
  intro f
  exact congrArg (fun T : sectionSpace →ₗ[ℂ] sectionSpace => T f) hmaps

/-- Inverse transport is constructed from the inverse label equivalence. -/
-- Review role: BRIDGE | CompactCubicKernelLift.lift_inverse
theorem lift_inverse (e : Vec ≃ Vec) (hK : PreservesKernel e) :
    lift e.symm (preservesKernel_inverse e hK) = (lift e hK).symm := by
  ext f z
  rfl

/-- Exact relations of label maps transfer to their calculated carrier maps. -/
-- Review role: MAIN | CompactCubicKernelLift.lift_inversion_relation
theorem lift_inversion_relation (e a : Vec ≃ Vec)
    (he : PreservesKernel e) (ha : PreservesKernel a)
    (hrel : ∀ z, e (a (e.symm z)) = a.symm z) :
    (lift e he).conj (lift a ha).toLinearMap = (lift a ha).symm.toLinearMap := by
  have hinv (z : Vec) : e (a.symm (e.symm z)) = a z := by
    apply a.symm.injective
    rw [← hrel]
    simp
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext z
  change (f : Vec → ℂ) (e (a.symm (e.symm z))) = (f : Vec → ℂ) (a z)
  rw [hinv]

/-- The actual quarter-phase point transport; its inverse is its matrix adjoint. -/
-- Review role: SUPPORT | CompactCubicKernelLift.quarterLabels
def quarterLabels : Vec ≃ Vec where
  toFun := (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec
  invFun := (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec
  left_inv z := by
    have h : (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      (axisEmbedding iCircle).property.1
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv z := by
    have h : (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) *
        (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 :=
      (axisEmbedding iCircle).property.2
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

-- Review role: BRIDGE | CompactCubicKernelLift.quarterLabels_preservesKernel
theorem quarterLabels_preservesKernel : PreservesKernel quarterLabels := by
  exact KernelSectionTransport.kernel_unitary_invariant true 3 _
    (axisEmbedding iCircle).property.1

/-- The generated carrier lift is the already calculated actual quarter input. -/
-- Review role: MAIN | CompactCubicKernelLift.lift_quarterLabels
theorem lift_quarterLabels : lift quarterLabels quarterLabels_preservesKernel = quarterInput := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  exact (quarterInput_eq_pullback f).symm

/-- Pointwise equality with the actual quarter label action suffices to identify
its carrier lift; no independent finite representation is required. -/
-- Review role: BRIDGE | CompactCubicKernelLift.lift_eq_quarter_of_label_action
theorem lift_eq_quarter_of_label_action (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (he : ∀ z, e z =
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) :
    lift e hK = quarterInput := by
  have h : e = quarterLabels := Equiv.ext he
  subst e
  exact lift_quarterLabels

/-- No exact automorphism of this same kernel can invert the actual quarter
label action: its derived full carrier map would contradict the trace test. -/
-- Review role: MAIN | CompactCubicKernelLift.no_kernel_label_inverter
theorem no_kernel_label_inverter (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (hrel : ∀ z, e (quarterLabels (e.symm z)) = quarterLabels.symm z) : False := by
  have h := lift_inversion_relation e quarterLabels hK quarterLabels_preservesKernel hrel
  rw [lift_quarterLabels] at h
  exact no_inverting_conjugator (lift e hK) h

/-- The actual quarter action needs identification only at the ten calculated
interior probes. No prior matrix representation for either label map is used. -/
-- Review role: MAIN | CompactCubicKernelLift.no_kernel_inversion_of_quarter_probes
theorem no_kernel_inversion_of_quarter_probes (e a : Vec ≃ Vec)
    (he : PreservesKernel e) (ha : PreservesKernel a)
    (hprobe : ∀ i, a (probe i) = quarterLabels (probe i))
    (hrel : ∀ z, e (a (e.symm z)) = a.symm z) : False := by
  have hid := lift_eq_of_probe_labels a quarterLabels ha quarterLabels_preservesKernel hprobe
  rw [lift_quarterLabels] at hid
  have h := lift_inversion_relation e a he ha hrel
  rw [hid] at h
  exact no_inverting_conjugator (lift e he) h

end Drk.FPL.CompactCubicKernelLift
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
