import Drk.Papers.NoFreeParameters.ActualPrimitiveContraction
import Drk.Papers.NoFreeParameters.ActualBoundaryPlaneExtension

/-!
Transport the actual primitive response using a real-linear equivalence of
the maintained metric and the SAME bare kernel. The source and target may
be different complete inputs. Only their produced boundary points are
identified by the transport; no equality of whole inputs is assumed.

Exact kernel transport carries the literal produced-marker jet. Its nullspace
and the real metric carry the actual normal phase plane. Injectivity of the
same jet on that plane then identifies the transported phase response, and
hence the primitive Levi contraction and its real scalar readout.

Complex linearity is a conclusion on the tested phase direction, not a
transport premise. The kernel and admitted states are nevertheless those of
the implemented complex CH2/CP2 construction. This does not identify an
arbitrary quaternionic/octonionic realization or supply its required isotropy.
-/

noncomputable section
namespace Drk.FPL.ActualPrimitiveRealTransport

open KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine ActualBoundaryScalarReadout
open ActualBoundaryPhasePlane ActualBoundaryJetDescent ActualBoundaryPlaneExtension
open ActualGeneratorSector ActualPrimitiveContraction

variable {compact : Bool} {Index : Type*} {s t : State compact Index}

/-- The same bare-kernel transport carries the literal produced-marker jet
between two actual boundary points, without a metric or admission premise. -/
-- Review role: BRIDGE | ActualPrimitiveRealTransport.actualJet_transport_real
theorem actualJet_transport_real (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) (v : Vec) :
    actualJet t (U v) = actualJet s v := by
  rw [actualJet_eq, actualJet_eq, ← hq]
  exact markerJet_transport U hkernel (producedAnchor s) v

/-- Kernel transport supplies horizontal covariance; the maintained metric
then transports the calculated phase plane between the admitted outputs. -/
-- Review role: MAIN | ActualPrimitiveRealTransport.actualPlane_transport_real
theorem actualPlane_transport_real
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) {v : Vec} :
    v ∈ actualPlane s ↔ U v ∈ actualPlane t := by
  rw [actualPlane_eq_phasePlane hs, actualPlane_eq_phasePlane ht]
  apply phasePlane_transport (producedAnchor_normSq hs) (producedAnchor_normSq ht)
    U hmetric
  intro x
  have hunit : ∑ i, Complex.normSq ((U (producedAnchor s)) i) = 1 := by
    rw [hq]
    exact producedAnchor_normSq ht
  simpa only [hq] using horizontal_transport_of_kernel U hkernel
    (producedAnchor_normSq hs) hunit x

/-- The transported response has the same actual jet as the target response.
Injectivity on the calculated target plane identifies the vectors. No
complex-linearity or independently supplied response covariance is used. -/
-- Review role: MAIN | ActualPrimitiveRealTransport.responseVector_transport_real
theorem responseVector_transport_real
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) :
    U (responseVector s) = responseVector t := by
  have hs_mem : responseVector s ∈ actualPlane s :=
    Submodule.subset_span (by simp)
  have ht_mem : responseVector t ∈ actualPlane t :=
    Submodule.subset_span (by simp)
  have hu_mem := (actualPlane_transport_real hs ht U hmetric hkernel hq).mp hs_mem
  have hj : actualJet t (U (responseVector s)) = actualJet t (responseVector t) := by
    rw [actualJet_transport_real U hkernel hq, actualJet_response hs,
      actualJet_response ht]
  have he : (⟨U (responseVector s), hu_mem⟩ : actualPlane t) =
      ⟨responseVector t, ht_mem⟩ := (actualJetEquiv ht).injective hj
  exact congrArg Subtype.val he

/-- The primitive Levi contraction is transported by the same real boundary
equivalence, retaining its calculated factor four. -/
-- Review role: MAIN | ActualPrimitiveRealTransport.primitiveVector_transport_real
theorem primitiveVector_transport_real
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) :
    U (primitiveVector s) = primitiveVector t := by
  rw [primitiveVector_eq_response hs, map_smul,
    responseVector_transport_real hs ht U hmetric hkernel hq,
    primitiveVector_eq_response ht]

/-- Every vector of the actual primitive line transports into the target
primitive line; equality of complete source states is not required. -/
-- Review role: BRIDGE | ActualPrimitiveRealTransport.primitiveLine_transport_real
theorem primitiveLine_transport_real
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) {v : Vec}
    (hv : v ∈ Submodule.span ℝ {primitiveVector s}) :
    U v ∈ Submodule.span ℝ {primitiveVector t} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, primitiveVector_transport_real hs ht U hmetric hkernel hq]
  exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩

/-- The primitive scalar readout is transported with the same tangent vector
and maintained metric, without a separately postulated scalar action. -/
-- Review role: MAIN | ActualPrimitiveRealTransport.scalarReadout_transport_real
theorem scalarReadout_transport_real
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) (v : Vec) :
    scalarReadout t (U v) = scalarReadout s v := by
  unfold scalarReadout
  rw [← primitiveVector_transport_real hs ht U hmetric hkernel hq]
  exact hmetric _ _

/-- A real kernel and metric symmetry fixing the produced boundary point
fixes the actual primitive vector even if no full-input fixedness is supplied. -/
-- Review role: MAIN | ActualPrimitiveRealTransport.primitiveVector_fixed_of_real_boundary
theorem primitiveVector_fixed_of_real_boundary
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) :
    U (primitiveVector s) = primitiveVector s :=
  primitiveVector_transport_real hs hs U hmetric hkernel hq

/-- The fixed-boundary consequence preserves the actual primitive line,
using the real transport calculation rather than complex linearity. -/
-- Review role: BRIDGE | ActualPrimitiveRealTransport.primitiveLine_preserved_of_real_boundary
theorem primitiveLine_preserved_of_real_boundary
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) {v : Vec}
    (hv : v ∈ Submodule.span ℝ {primitiveVector s}) :
    U v ∈ Submodule.span ℝ {primitiveVector s} :=
  primitiveLine_transport_real hs hs U hmetric hkernel hq hv

end Drk.FPL.ActualPrimitiveRealTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
