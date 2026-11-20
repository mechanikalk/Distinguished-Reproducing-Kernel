import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations
import Drk.Papers.NoFreeParameters.GlobalReturnRealization
import Drk.Papers.NoFreeParameters.IntrinsicPresentationTransport
import Drk.Papers.DistinguishedReproducingKernel.SectionExtensionCovariance

/-!
Recover the section operator from the actual generated presentation limits.

The carried kernel, phase and anchor are held fixed while indexed section
content varies. The resulting content action is complex-linear even though
the whole-state generator depends nonlinearly on the carried configuration.
Any proposal realizing THESE generated presentations has this same content
action. No continuous-linear candidate operator is supplied for it.

In the existing analytic realization, the produced images of ALL kernel
sections have their Gram identity calculated from the same shared return.
The existing RKHS extension is then identified with the actual produced
content. An unspecified presentation family is not identified with this
family, and no universal dimension-selection claim is made.
-/

noncomputable section
namespace Drk.FPL.ActualPresentationOperator

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport GeneratedSectionPresentations

/-- Vary all indexed section content while retaining the same geometric data.
This uses the existing whole-state type, not a linear structure on whole states. -/
-- Review role: SUPPORT | ActualPresentationOperator.withContent
def withContent {compact : Bool} {Index : Type*} (s : State compact Index)
    (content : Index → sectionSpan compact) : State compact Index :=
  { s with content := content }

section Actual

variable {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)

include hreal

/-- Limit identification gives equality with this SAME constructed successor,
without assuming linearity or continuity of the candidate action. -/
-- Review role: BRIDGE | ActualPresentationOperator.successor_of_generated_limits
theorem successor_of_generated_limits (s : State compact Index) :
    P.successor s = (gluedProposal compact Index).successor s := by
  have hout : (gluedProposal compact Index).action s =
      some (gluedKernel compact Index s, (gluedProposal compact Index).successor s) := rfl
  exact P.successor_of_output ((hreal _ _).mpr
    (((presentations_realize compact Index) _ _).mp hout))

/-- The actual produced section is identified before it is given operator type. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_content_pullback
theorem actual_content_pullback (s : State compact Index) (i : Index) :
    ((P.successor s).content i : Section) =
      pullback (stateGenerator s) (s.content i : Section) := by
  rw [successor_of_generated_limits P hreal]
  rfl

/-- Calculate the coefficient-linear finite rule for every allowed expansion
of every indexed input section. The resulting function is the actual output. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_finite_section_return
theorem actual_finite_section_return (s : State compact Index)
    (e : Presentation s) (i : Index) :
    ((P.successor s).content i : Section) =
      Finsupp.linearCombination ℂ
        (fun w => kernelSection compact 3 ((stateGenerator s).mulVec w)) (e i).val := by
  rw [actual_content_pullback P hreal]
  exact (transported_expansion compact (stateGenerator s) (s.content i) (e i)).symm

/-- Additivity follows for the actual section readout at fixed geometric data. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_fixed_content_add
theorem actual_fixed_content_add (s : State compact Index)
    (f g : Index → sectionSpan compact) (i : Index) :
    ((P.successor (withContent s (f + g))).content i : Section) =
      ((P.successor (withContent s f)).content i : Section) +
      ((P.successor (withContent s g)).content i : Section) := by
  simp only [actual_content_pullback P hreal]
  change pullback (stateGenerator s) ((f i : Section) + (g i : Section)) = _
  exact (pullback (stateGenerator s)).map_add _ _

/-- Complex homogeneity is likewise inherited; it is not an action axiom. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_fixed_content_smul
theorem actual_fixed_content_smul (s : State compact Index)
    (a : ℂ) (f : Index → sectionSpan compact) (i : Index) :
    ((P.successor (withContent s (a • f))).content i : Section) =
      a • ((P.successor (withContent s f)).content i : Section) := by
  simp only [actual_content_pullback P hreal]
  change pullback (stateGenerator s) (a • (f i : Section)) = _
  exact (pullback (stateGenerator s)).map_smul a _

end Actual

section Hilbert

open GlobalReturnRealization
open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    (compact : Bool) (δ : ℂ) (u : Vec)
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (coord : X → Vec) (F : X ≃ X)
    (hcoord : ∀ x, coord (F x) = (sharedReturn δ u).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))

include hδ hu hcoord hK

/-- The actual constructed label images have exact Gram return. It comes from
the same calculated shared return, not from the abstract kernel-output field. -/
-- Review role: BRIDGE | ActualPresentationOperator.produced_images_gram
theorem produced_images_gram :
    DRK.KernelSectionExtension.GramPreserving (fun w => RKHS.kerFun H (F w) 1) := by
  intro z w
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simpa using kernel_covariance compact δ u hδ hu coord F hcoord hK z w

/-- The dense extension of those actual images is the already constructed
section operator. Uniqueness fixes the extension, not the choice of images. -/
-- Review role: BRIDGE | ActualPresentationOperator.produced_extension_eq
theorem produced_extension_eq :
    DRK.KernelSectionExtension.operator (fun w => RKHS.kerFun H (F w) 1) =
      (sectionOperator compact δ u hδ hu coord F hcoord hK).toLinearIsometry.toContinuousLinearMap :=
  DRK.KernelSectionExtension.operator_unique _
    (produced_images_gram compact δ u hδ hu coord F hcoord hK) _
    (sectionOperator_section compact δ u hδ hu coord F hcoord hK)

end Hilbert

section ActualHilbert

open GlobalReturnRealization

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Actual presentation limits produce the values of the unique isometric
extension on every represented content component. There is no supplied
continuous-linear operator representing the candidate P. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_content_generated_extension
theorem actual_content_generated_extension (compact : Bool) {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)
    (s : State compact Index) (hs : ValidFrame s)
    (coord : X → Vec) (F : X ≃ X)
    (hcoord : ∀ x, coord (F x) = (sharedReturn s.phase s.direction).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))
    (i : Index) (a : H) (ha : ∀ x, a x = (s.content i : Section) (coord x)) (x : X) :
    ((P.successor s).content i : Section) (coord x) =
      (DRK.KernelSectionExtension.operator (fun w => RKHS.kerFun H (F w) 1) a) x := by
  rw [produced_extension_eq compact s.phase s.direction hs.1 hs.2 coord F hcoord hK]
  change _ = (sectionOperator compact s.phase s.direction hs.1 hs.2 coord F hcoord hK a) x
  rw [sectionOperator_apply, ha,
    inverse_coordinates s.phase s.direction hs.1 hs.2 coord F hcoord]
  rw [actual_content_pullback P hreal]
  change (s.content i : Section) ((sharedReturn s.phase s.direction).conjTranspose.mulVec
    (coord x)) = _
  rfl

/-- The actual output has a unique RKHS representative, obtained from the
derived extension, with the SAME norm. Neither the output representative nor
an operator acting on it is separately supplied. -/
-- Review role: BRIDGE | ActualPresentationOperator.actual_content_unique_isometric_readout
theorem actual_content_unique_isometric_readout (compact : Bool) {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)]
    [T2Space (Kernel × State compact Index)]
    (P : DRK.ClosureProposal Kernel (State compact Index))
    (hreal : DRK.Analytic.Realizes (presentations compact Index) atTop P)
    (s : State compact Index) (hs : ValidFrame s)
    (coord : X → Vec) (F : X ≃ X)
    (hcoord : ∀ x, coord (F x) = (sharedReturn s.phase s.direction).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))
    (i : Index) (a : H) (ha : ∀ x, a x = (s.content i : Section) (coord x)) :
    ∃! b : H, (∀ x, b x = ((P.successor s).content i : Section) (coord x)) ∧
      ‖b‖ = ‖a‖ := by
  refine ⟨DRK.KernelSectionExtension.operator (fun w => RKHS.kerFun H (F w) 1) a,
    ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact (actual_content_generated_extension compact P hreal s hs coord F hcoord hK
      i a ha x).symm
  · exact DRK.KernelSectionExtension.norm_preserved _
      (produced_images_gram compact s.phase s.direction hs.1 hs.2 coord F hcoord hK) a
  · intro b hb
    apply RKHS.ext
    intro x
    rw [hb.1]
    exact actual_content_generated_extension compact P hreal s hs coord F hcoord hK
      i a ha x

end ActualHilbert

section IntrinsicCovariance

open Matrix CommutatorSelection IntrinsicPresentationTransport
open DRK.KernelSectionExtension

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The previously computed intrinsic label transport now acts on the entire
completed RKHS. All three operators are generated from their section images.
The source exact return supplies Gram preservation; the moved return's Gram
identity and operator covariance are derived. Coordinate injectivity is not
needed: equality of the represented section functions suffices. -/
-- Review role: BRIDGE | ActualPresentationOperator.intrinsic_completed_operator_covariance
theorem intrinsic_completed_operator_covariance {n : ℕ}
    (compact : Bool) (p : ℕ) (coord : X → Fin n → ℂ)
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact p (coord z) (coord w))
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Fin n → ℂ) (F G : X → X) (V : X ≃ X)
    (hF : ∀ w, coord (F w) = (tangentGenerator u v).mulVec (coord w))
    (hG : ∀ w, coord (G w) =
      (tangentGenerator (U.mulVec u) (U.mulVec v)).mulVec (coord w))
    (hV : ∀ w, coord (V w) = U.mulVec (coord w))
    (hreturn : ∀ z w, RKHS.kernel H (F z) (F w) 1 = RKHS.kernel H z w 1)
    (a : H) :
    operator (fun x => RKHS.kerFun H (G x) 1)
        (operator (fun x => RKHS.kerFun H (V x) 1) a) =
      operator (fun x => RKHS.kerFun H (V x) 1)
        (operator (fun x => RKHS.kerFun H (F x) 1) a) := by
  have hVK (z w : X) : RKHS.kernel H (V z) (V w) 1 = RKHS.kernel H z w 1 := by
    rw [hK, hK, hV, hV]
    exact kernel_unitary_invariant compact p U hU _ _
  let W : H ≃ₗᵢ[ℂ] H := weightedUnitary V (fun _ => 1) V.surjective
    (by simp) (by simpa using hVK)
  have hW (x : X) : W (RKHS.kerFun H x 1) = RKHS.kerFun H (V x) 1 := by
    simpa [W] using weightedUnitary_section V (fun _ => (1 : ℂ)) V.surjective
      (by simp) (by simpa using hVK) x
  have hgram : GramPreserving (fun x => RKHS.kerFun H (F x) 1) := by
    intro z w
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
    simpa using hreturn z w
  have himages (x : X) : RKHS.kerFun H (G (V x)) 1 = W (RKHS.kerFun H (F x) 1) := by
    rw [hW]
    apply RKHS.ext
    intro z
    rw [RKHS.kerFun_apply, RKHS.kerFun_apply, hK, hK]
    have hc : coord (G (V x)) = coord (V (F x)) := by
      rw [hG, hV, hV, hF]
      exact intrinsic_label_conjugacy U hU u v (coord x)
    rw [hc]
  have heq := DRK.SectionExtensionCovariance.operator_covariant W V V.surjective hW
    (fun x => RKHS.kerFun H (F x) 1) (fun x => RKHS.kerFun H (G x) 1) hgram himages a
  have hone : weightedImages (H := H) V (fun _ => 1) =
      (fun x => RKHS.kerFun H (V x) 1) := by
    funext x
    simp [weightedImages]
  have hWop (b : H) : W b = operator (fun x => RKHS.kerFun H (V x) 1) b := by
    change operator (weightedImages V (fun _ => 1)) b = _
    rw [hone]
  simpa only [hWop] using heq

end IntrinsicCovariance

end Drk.FPL.ActualPresentationOperator
