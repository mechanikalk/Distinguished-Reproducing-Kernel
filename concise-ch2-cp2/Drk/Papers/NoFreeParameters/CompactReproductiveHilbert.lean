import Drk.Papers.NoFreeParameters.CompactCubicQuotientMetric
import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
The compact reproductive action on its complete ten-dimensional Hilbert carrier.
The metric is the inverse-multinomial metric already computed from the cubic
kernel, not an extra metric chosen for the return. Kernel invariance extends
over the span of all sections to prove that the actual section transport is
unitary. Specializing to the state's own shared return identifies this unitary
action with every indexed section of its actual compact successor.

This is an exact algebraic RKHS certificate for the compact chart sections. It
does not construct a projective quotient topology or a global integration
measure on CP2.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactReproductiveHilbert

open CompactCubicSections CompactCubicQuotientMetric KernelJetCarrier
open KernelSectionTransport GlobalReturnSuccessor IntrinsicPhaseSuccessor
open scoped InnerProductSpace

/-- Coordinates of the entire actual compact section carrier, whose rank ten
was derived from the actual kernel sections. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.carrierCoordinates
def carrierCoordinates : sectionSpan true ≃ₗ[ℂ] (Fin 10 → ℂ) :=
  (LinearEquiv.ofEq _ _ kernel_sections_span_eq).trans coordinateEquiv.symm

/-- The actual full compact carrier with the metric calculated from K3. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.carrierFeature
def carrierFeature : sectionSpan true ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  carrierCoordinates.trans feature

/-- The existing actual sectionTransport, with its linearity made explicit. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.carrierTransport
def carrierTransport (U : Matrix (Fin 2) (Fin 2) ℂ) :
    sectionSpan true →ₗ[ℂ] sectionSpan true where
  toFun := sectionTransport true U
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' a f := by apply Subtype.ext; rfl

/-- Coefficient action of the actual pullback on every cubic section. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.coefficientTransport
def coefficientTransport (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) :=
  carrierCoordinates.toLinearMap.comp
    ((carrierTransport U).comp carrierCoordinates.symm.toLinearMap)

private theorem synthesis_carrierCoordinates (f : sectionSpan true) :
    synthesis (carrierCoordinates f) = (f : CompactCubicSections.Vec → ℂ) := by
  change (coordinateEquiv (coordinateEquiv.symm
    ((LinearEquiv.ofEq _ _ kernel_sections_span_eq) f)) : CompactCubicSections.Vec → ℂ) = _
  simp

/-- An actual compact reproducing section, as an element of the constructor's
complete section carrier. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.coherentSection
def coherentSection (w : CompactCubicSections.Vec) : sectionSpan true :=
  ⟨kernelSection true 3 w, Submodule.subset_span ⟨w, rfl⟩⟩

private theorem coherentSection_coordinates (w : CompactCubicSections.Vec) :
    carrierCoordinates (coherentSection w) = kernelCoefficients w := by
  apply synthesis_injective
  rw [synthesis_carrierCoordinates, ← kernelSection_eq_synthesis]
  rfl

/-- Evaluation on the actual carrier is reproduced by its original compact
kernel, using the SAME ten-dimensional metric as the unitary return. -/
-- Review role: MAIN | CompactReproductiveHilbert.carrier_reproducing
theorem carrier_reproducing (w : CompactCubicSections.Vec) (f : sectionSpan true) :
    inner ℂ (carrierFeature (coherentSection w)) (carrierFeature f) = f.val w := by
  change inner ℂ (feature (carrierCoordinates (coherentSection w)))
    (feature (carrierCoordinates f)) = _
  rw [coherentSection_coordinates, feature_reproducing,
    synthesis_carrierCoordinates]

/-- Kernel vectors retain the literal compact kernel Gram matrix. -/
-- Review role: MAIN | CompactReproductiveHilbert.carrier_kernel_gram
theorem carrier_kernel_gram (z w : CompactCubicSections.Vec) :
    inner ℂ (carrierFeature (coherentSection z)) (carrierFeature (coherentSection w)) =
      kernel true 3 z w := by
  rw [carrier_reproducing]
  rfl

/-- Coefficient transport is identified by the original functions, without
replacing the successor with an independently defined polynomial action. -/
-- Review role: BRIDGE | CompactReproductiveHilbert.synthesis_transport
theorem synthesis_transport (U : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 10 → ℂ) :
    synthesis (coefficientTransport U c) = pullback U (synthesis c) := by
  change synthesis (carrierCoordinates
    (sectionTransport true U (carrierCoordinates.symm c))) = _
  rw [synthesis_carrierCoordinates]
  change pullback U (carrierCoordinates.symm c : CompactCubicSections.Vec → ℂ) = _
  have h := synthesis_carrierCoordinates (carrierCoordinates.symm c)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]

/-- The coefficient action sends the actual coherent section at w to that
at Uw; this is the same label law as the reproductive construction. -/
-- Review role: BRIDGE | CompactReproductiveHilbert.coefficientTransport_kernel
theorem coefficientTransport_kernel (U : Matrix (Fin 2) (Fin 2) ℂ) (w : CompactCubicSections.Vec) :
    coefficientTransport U (kernelCoefficients w) = kernelCoefficients (U.mulVec w) := by
  apply synthesis_injective
  rw [synthesis_transport, ← kernelSection_eq_synthesis, pullback_section,
    kernelSection_eq_synthesis]

private theorem kernelCoefficients_span :
    Submodule.span ℂ (Set.range kernelCoefficients) = ⊤ := by
  apply Submodule.map_injective_of_injective synthesis_injective
  rw [Submodule.map_span, Submodule.map_top]
  have he : synthesis '' Set.range kernelCoefficients =
      Set.range (kernelSection true 3 : CompactCubicSections.Vec → (CompactCubicSections.Vec → ℂ)) := by
    ext f
    constructor
    · rintro ⟨c, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, kernelSection_eq_synthesis w⟩
    · rintro ⟨w, rfl⟩
      exact ⟨kernelCoefficients w, ⟨w, rfl⟩, (kernelSection_eq_synthesis w).symm⟩
  rw [he, kernel_sections_span_eq]
  rfl

/-- Exact kernel Gram preservation extends to ALL ten coefficients. -/
-- Review role: MAIN | CompactReproductiveHilbert.coefficient_inner_preserved
theorem coefficient_inner_preserved (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (c d : Fin 10 → ℂ) :
    inner ℂ (feature (coefficientTransport U c)) (feature (coefficientTransport U d)) =
      inner ℂ (feature c) (feature d) := by
  have hc : c ∈ Submodule.span ℂ (Set.range kernelCoefficients) := by
    rw [kernelCoefficients_span]; trivial
  have hd : d ∈ Submodule.span ℂ (Set.range kernelCoefficients) := by
    rw [kernelCoefficients_span]; trivial
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨z, rfl⟩ := hc
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨w, rfl⟩ := hd
      rw [coefficientTransport_kernel, coefficientTransport_kernel,
        feature_kernel_gram, feature_kernel_gram]
      exact kernel_unitary_invariant true 3 U hU z w
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, inner_add_right, hx, hy]
    | smul a x _ hx => simp only [map_smul, inner_smul_right, hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, inner_add_left, hx, hy]
  | smul a x _ hx => simp only [map_smul, inner_smul_left, hx]

/-- The existing sectionTransport preserves the independently computed
compact reproducing metric on the complete actual carrier. -/
-- Review role: MAIN | CompactReproductiveHilbert.sectionTransport_inner
theorem sectionTransport_inner (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (f g : sectionSpan true) :
    inner ℂ (carrierFeature (sectionTransport true U f))
        (carrierFeature (sectionTransport true U g)) =
      inner ℂ (carrierFeature f) (carrierFeature g) := by
  simpa only [coefficientTransport, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, carrierTransport,
    LinearMap.coe_mk, AddHom.coe_mk, carrierFeature, LinearEquiv.trans_apply]
    using coefficient_inner_preserved U hU (carrierCoordinates f) (carrierCoordinates g)

private theorem transport_inverse (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (f : sectionSpan true) :
    sectionTransport true U (sectionTransport true U.conjTranspose f) = f := by
  apply Subtype.ext
  funext z
  change (f : CompactCubicSections.Vec → ℂ)
    (U.conjTranspose.conjTranspose.mulVec (U.conjTranspose.mulVec z)) = _
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp hU, Matrix.one_mulVec]

/-- Surjectivity is supplied by the actual inverse pullback, not by an
assumption that a metric-preserving map has full range. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.carrierEquiv
def carrierEquiv (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) : sectionSpan true ≃ₗ[ℂ] sectionSpan true where
  toLinearMap := carrierTransport U
  invFun := sectionTransport true U.conjTranspose
  left_inv f := by
    have hV : U.conjTranspose.conjTranspose * U.conjTranspose = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp hU
    simpa only [Matrix.conjTranspose_conjTranspose] using
      transport_inverse U.conjTranspose hV f
  right_inv := transport_inverse U hU

/-- The full ten-dimensional unitary representation of the actual compact
transport, in the kernel-derived Hilbert coordinates. -/
-- Review role: SUPPORT | CompactReproductiveHilbert.hilbertReturn
def hilbertReturn (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) :
    EuclideanSpace ℂ (Fin 10) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  (carrierFeature.symm.trans ((carrierEquiv U hU).trans carrierFeature)).isometryOfInner
    (fun x y => by
      change inner ℂ (carrierFeature (sectionTransport true U (carrierFeature.symm x)))
        (carrierFeature (sectionTransport true U (carrierFeature.symm y))) = _
      rw [sectionTransport_inner U hU, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply])

/-- The Hilbert-space map is exactly the original section action. -/
-- Review role: MAIN | CompactReproductiveHilbert.hilbertReturn_sectionTransport
theorem hilbertReturn_sectionTransport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (f : sectionSpan true) :
    hilbertReturn U hU (carrierFeature f) = carrierFeature (sectionTransport true U f) := by
  change carrierFeature (sectionTransport true U (carrierFeature.symm (carrierFeature f))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The entire compact successor content is acted on by this SAME unitary,
with U calculated from the actual input phase and anchor. -/
-- Review role: MAIN | CompactReproductiveHilbert.successor_content_unitary
theorem successor_content_unitary {Index : Type*} (s : State true Index)
    (hs : ValidFrame s) (i : Index) :
    carrierFeature ((gluedStep true Index s).content i) =
      hilbertReturn (sharedReturn s.phase s.direction)
        (sharedReturn_unitary s.phase s.direction hs.1 hs.2)
        (carrierFeature (s.content i)) := by
  rw [hilbertReturn_sectionTransport]
  rfl

/-- Every pair of retained indexed sections keeps its exact original
compact RKHS inner product under the actual recursive successor. -/
-- Review role: MAIN | CompactReproductiveHilbert.successor_content_inner
theorem successor_content_inner {Index : Type*} (s : State true Index)
    (hs : ValidFrame s) (i j : Index) :
    inner ℂ (carrierFeature ((gluedStep true Index s).content i))
        (carrierFeature ((gluedStep true Index s).content j)) =
      inner ℂ (carrierFeature (s.content i)) (carrierFeature (s.content j)) := by
  rw [successor_content_unitary s hs i, successor_content_unitary s hs j]
  exact (hilbertReturn (sharedReturn s.phase s.direction)
    (sharedReturn_unitary s.phase s.direction hs.1 hs.2)).inner_map_map _ _

end Drk.FPL.CompactReproductiveHilbert
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
