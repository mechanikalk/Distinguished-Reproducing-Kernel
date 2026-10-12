import Drk.Papers.NoFreeParameters.ActualBoundaryJetDescent
import Drk.Papers.NoFreeParameters.QuaternionicInvariantPlaneObstruction

/-!
The literal produced-marker jet is a real-linear coordinate on its calculated
radial/phase plane. It supplies the decoder equivalence needed to restrict an
ambient transport to the SAME scalar carrier. No independent scalar action or
new normalization of the marker is introduced.

Maintained-metric transport preserving the jet nullspace preserves the plane.
Restricting that ambient action and using the calculated decoder then rules
out a quaternionic extension of its same nonzero circle weight. For exact
bare-kernel symmetries fixing the produced anchor, the plane is fixed pointwise.

This is an extension test for the existing complex construction, not a
field-neutral derivation of its rank or of quaternionic boundary invariance.
-/

noncomputable section
namespace Drk.FPL.ActualBoundaryPlaneExtension

open KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryPhasePlane
open ActualBoundaryJetDescent ActualGeneratorSector

variable {compact : Bool} {Index : Type*} {s : State compact Index}

/-- The actual jet is real-linear, calculated after the section is produced. -/
-- Review role: BRIDGE | ActualBoundaryPlaneExtension.actualJetLinear
def actualJetLinear (hs : GluedAdmitted compact Index s) : Vec →ₗ[ℝ] ℂ where
  toFun := actualJet s
  map_add' v w := by
    simp only [actualJet_eq, markerJet_formula (producedAnchor_normSq hs),
      overlap, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a v := by
    simp only [actualJet_eq, markerJet_formula (producedAnchor_normSq hs),
      overlap, Pi.smul_apply, Complex.real_smul, RingHom.id_apply,
      Fin.sum_univ_two]
    ring

/-- The raw jet, with its original nonzero scale, identifies the actual plane
with the scalar carrier. Bijectivity is supplied by the produced-section calculation. -/
-- Review role: BRIDGE | ActualBoundaryPlaneExtension.actualJetEquiv
def actualJetEquiv (hs : GluedAdmitted compact Index s) : actualPlane s ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective ((actualJetLinear hs).comp (actualPlane s).subtype) (by
    constructor
    · intro v w h
      obtain ⟨x, _, hx⟩ := actualJet_bijective_on_plane hs (actualJet s v)
      exact (hx v rfl).trans (hx w h.symm).symm
    · intro z
      obtain ⟨v, hv, _⟩ := actualJet_bijective_on_plane hs z
      exact ⟨v, hv⟩)

-- Review role: BRIDGE | ActualBoundaryPlaneExtension.actualJetEquiv_apply
theorem actualJetEquiv_apply (hs : GluedAdmitted compact Index s) (v : actualPlane s) :
    actualJetEquiv hs v = actualJet s v := rfl

/-- Preserving the jet's zero directions and the maintained metric suffices
to preserve its calculated plane; the action need only be real-linear. -/
-- Review role: MAIN | ActualBoundaryPlaneExtension.actualPlane_preserved_of_jet_nullspace
theorem actualPlane_preserved_of_jet_nullspace (hs : GluedAdmitted compact Index s)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hnull : ∀ x, actualJet s (U x) = 0 ↔ actualJet s x = 0) {v : Vec} :
    v ∈ actualPlane s ↔ U v ∈ actualPlane s := by
  apply actualPlane_preserved_boundary hs U hmetric
  intro x
  simpa only [actualJet_zero_iff_horizontal hs] using (hnull x).symm

/-- The existing exact kernel-boundary hypotheses actually fix the plane
pointwise: its scalar jet is preserved and is injective on the plane. -/
-- Review role: MAIN | ActualBoundaryPlaneExtension.actualPlane_pointwise_fixed_of_kernel_boundary
theorem actualPlane_pointwise_fixed_of_kernel_boundary
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s)
    {v : Vec} (hv : v ∈ actualPlane s) : U v = v := by
  have huv := (actualPlane_preserved_of_kernel_boundary hs U hmetric hkernel hq).mp hv
  have hj : actualJet s (U v) = actualJet s v := by
    simp only [actualJet_eq]
    simpa only [hq] using markerJet_transport U hkernel (producedAnchor s) v
  have he : (⟨U v, huv⟩ : actualPlane s) = ⟨v, hv⟩ :=
    (actualJetEquiv hs).injective hj
  exact congrArg Subtype.val he

open QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding (circleEmbedding)
open QuaternionicInvariantPlaneObstruction

/-- A real quaternionic action extending the actual scalar circle cannot
preserve the maintained metric and the SAME produced jet nullspace. Plane
invariance, decoder bijectivity and the scalar representation are derived.
The nullspace-preservation and same-circle identifications remain explicit:
this excludes such an extension of this construction, not every H candidate. -/
-- Review role: MAIN | ActualBoundaryPlaneExtension.no_quaternionic_extension_preserving_actual_boundary
theorem no_quaternionic_extension_preserving_actual_boundary
    (hs : GluedAdmitted compact Index s)
    (ρ : PhaseGroup →* (Vec ≃ₗ[ℝ] Vec))
    (hmetric : ∀ g x y, realPairing (ρ g x) (ρ g y) = realPairing x y)
    (hnull : ∀ g x, actualJet s (ρ g x) = 0 ↔ actualJet s x = 0)
    (hcircle : ∀ ζ : unitary ℂ,
      ρ (circleEmbedding ζ) (producedAnchor s) = (ζ : ℂ) • producedAnchor s) : False := by
  let τ : PhaseGroup →* Module.End ℝ Vec :=
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom :
      (Vec ≃ₗ[ℝ] Vec) →* Module.End ℝ Vec).comp ρ
  have hpres : ∀ g x, x ∈ actualPlane s → τ g x ∈ actualPlane s := by
    intro g x hx
    exact (actualPlane_preserved_of_jet_nullspace hs (ρ g) (hmetric g) (hnull g)).mp hx
  have hq : producedAnchor s ∈ actualPlane s :=
    Submodule.subset_span (by simp)
  let q : actualPlane s := ⟨producedAnchor s, hq⟩
  have heq : actualJetEquiv hs q = -(scalarVelocity compact : ℂ) := by
    change actualJet s (producedAnchor s) = _
    rw [actualJet_eq]
    simpa using markerJet_on_complex_line (compact := compact) (producedAnchor_normSq hs) 1
  apply no_invariant_plane_on_phase_orbit τ (actualPlane s) hpres (actualJetEquiv hs) q
  · rw [heq]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (scalarVelocity_nonzero compact))
  · intro ζ
    change actualJet s (ρ (circleEmbedding ζ) (producedAnchor s)) =
      (ζ : ℂ) * actualJetEquiv hs q
    rw [hcircle, heq, actualJet_eq,
      markerJet_on_complex_line (producedAnchor_normSq hs)]
    ring

end Drk.FPL.ActualBoundaryPlaneExtension
