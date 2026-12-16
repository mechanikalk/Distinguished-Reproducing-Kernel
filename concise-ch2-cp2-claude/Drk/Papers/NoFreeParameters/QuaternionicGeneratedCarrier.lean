import Drk.Papers.NoFreeParameters.QuaternionicProducedLineTransport

/-!
The smallest real linear carrier containing the same nonzero actual decoded
phase and closed under left unit-quaternion transport is the whole quaternion
space. Already the two quarter transports i and j generate this closure.
Thus a larger carrier can arise from the specified symmetry orbit itself;
its additional directions are not external padding or an arbitrary choice.

This is a calculation of symmetry closure of the actual complex construction's
readout after its explicit quaternion-valued continuation. It constructs no
quaternionic successor, kernel integral, admitted state or presentation family.
It neither asserts that the DRK datum admits this larger carrier nor derives
C7 exhaustion or a quaternionic counterexample to the complete datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicGeneratedCarrier

open Quaternion QuaternionicGeneratorContraction QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding QuaternionicProducedLineTransport
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ProducedPhaseCharacter
open ActualBoundaryMarker ProducedPhaseReconstruction

local notation "ℍ" => Quaternion ℝ

/-- A nonzero quaternion and invariance under just the two quarter transports
already force a real linear carrier to contain every quaternion. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.eq_top_of_i_j_stable
theorem eq_top_of_i_j_stable (L : Submodule ℝ ℍ) {d : ℍ} (hd : d ≠ 0)
    (hmem : d ∈ L)
    (hi : ∀ x ∈ L, iUnit * x ∈ L)
    (hj : ∀ x ∈ L, jUnit * x ∈ L) : L = ⊤ := by
  have hik : iUnit * jUnit = kUnit := by
    apply Quaternion.ext <;> norm_num [iUnit, jUnit, kUnit]
  have hkd : kUnit * d ∈ L := by
    rw [← hik, mul_assoc]
    exact hi _ (hj d hmem)
  have htop : L.comap (right d) = ⊤ := by
    apply top_unique
    rw [← quaternionBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro x ⟨a, rfl⟩
    change quaternionBasis a * d ∈ L
    rw [quaternionBasis_apply]
    fin_cases a
    · simpa [basisVector] using hmem
    · simpa [basisVector] using hi d hmem
    · simpa [basisVector] using hj d hmem
    · simpa [basisVector] using hkd
  have hall (x : ℍ) : x * d ∈ L := by
    change x ∈ L.comap (right d)
    rw [htop]
    trivial
  apply top_unique
  intro x _
  have h := hall (x * d⁻¹)
  simpa only [mul_assoc, inv_mul_cancel₀ hd, mul_one] using h

/-- The real linear span of the full unit-quaternion orbit of the readout. -/
-- Review role: SUPPORT | QuaternionicGeneratedCarrier.orbitSpan
def orbitSpan (d : ℍ) : Submodule ℝ ℍ :=
  Submodule.span ℝ (Set.range (fun q : PhaseGroup => (q : ℍ) * d))

/-- Identity transport retains the original readout in its generated carrier. -/
-- Review role: BRIDGE | QuaternionicGeneratedCarrier.mem_orbitSpan
theorem mem_orbitSpan (d : ℍ) : d ∈ orbitSpan d := by
  apply Submodule.subset_span
  exact ⟨1, by simp⟩

/-- Composition and real linearity preserve the orbit-generated carrier. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.orbitSpan_stable
theorem orbitSpan_stable (d : ℍ) (q : PhaseGroup) (x : ℍ)
    (hx : x ∈ orbitSpan d) : (q : ℍ) * x ∈ orbitSpan d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨q * r, by change ((q : ℍ) * (r : ℍ)) * d = _; rw [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [mul_add] using (orbitSpan d).add_mem hx hy
  | smul c x _ hx =>
    simpa only [QuaternionicBoundaryObstruction.mul_real_smul] using (orbitSpan d).smul_mem c hx

/-- Any invariant real submodule retaining the readout contains this orbit
span. This establishes minimality without selecting extra directions. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.orbitSpan_le
theorem orbitSpan_le (d : ℍ) (L : Submodule ℝ ℍ) (hd : d ∈ L)
    (hstable : ∀ q : PhaseGroup, ∀ x ∈ L, (q : ℍ) * x ∈ L) :
    orbitSpan d ≤ L := by
  apply Submodule.span_le.mpr
  rintro x ⟨q, rfl⟩
  exact hstable q d hd

/-- Every nonzero phase generates all four real quaternionic directions
when closure under the same unit-quaternion action is required. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.orbitSpan_eq_top
theorem orbitSpan_eq_top {d : ℍ} (hd : d ≠ 0) : orbitSpan d = ⊤ := by
  apply eq_top_of_i_j_stable (orbitSpan d) hd (mem_orbitSpan d)
  · intro x hx
    exact orbitSpan_stable d iPhase x hx
  · intro x hx
    exact orbitSpan_stable d jPhase x hx

/-- Admission of the existing complex successor supplies the nonzero actual
decoded scalar. Its quaternionic symmetry closure is therefore full. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.actual_phase_orbitSpan_eq_top
theorem actual_phase_orbitSpan_eq_top {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    orbitSpan (complexScalar (decodedPhase s)) = ⊤ :=
  orbitSpan_eq_top (complexScalar_nonzero (decodedPhase_nonzero hs))

/-- The statement applies to the literal produced marker, after its spatial
decoder, with every original indexed section retained by enrichment. -/
-- Review role: MAIN | QuaternionicGeneratedCarrier.actual_marker_orbitSpan_eq_top
theorem actual_marker_orbitSpan_eq_top {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hanchor : s.direction = ![1, 0]) :
    orbitSpan (axisReadout (complexVector (directionFromSection (1 / 2 : ℂ)
      (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section)))) = ⊤ :=
  orbitSpan_eq_top (actual_marker_nonzero hs hanchor)

end Drk.FPL.QuaternionicGeneratedCarrier
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
