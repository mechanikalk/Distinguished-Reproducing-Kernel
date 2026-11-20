import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor
import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension
import Drk.Papers.DistinguishedReproducingKernel.KernelRealization
import Drk.Papers.DistinguishedReproducingKernel.WholeStateResponse

/-!
Realize the SAME constructed shared return on its actual kernel-section space.
The existing RKHS is on a domain X with coordinates in the chart, rather than
an asserted noncompact RKHS on every vector. Its canonical-kernel realization
and the domain label action are explicit analytic realization data. The
coordinate action, section Gram identity, completed operator and represented
successor content are then connected by calculation, without a supplied
Hilbert operator, covariance identity, or whole-state action identification.
Restricting the constructed admitted domain to RKHS-representable content
preserves predecessors and recursive closure under this unchanged action.

This realizes the dimension-two construction in GlobalReturnSuccessor. It
does not assert existence of the analytic realization on an arbitrary domain,
or that this constructed branch is forced by the full DRK datum.
-/

noncomputable section
namespace Drk.FPL.GlobalReturnRealization

open Matrix GlobalReturnSuccessor KernelJetCarrier KernelSectionTransport
open scoped InnerProductSpace

/-- The noncompact coordinate domain, not the entire affine vector space. -/
-- Review role: SUPPORT | GlobalReturnRealization.ChartBall
def ChartBall := {z : Vec // ∑ i, Complex.normSq (z i) < 1}

private theorem unitary_normSq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (z : Vec) :
    ∑ i, Complex.normSq ((U.mulVec z) i) = ∑ i, Complex.normSq (z i) := by
  have hov : overlap (U.mulVec z) (U.mulVec z) = overlap z z := by
    simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
      overlap_adjoint U.conjTranspose z (U.mulVec z)
  have h := congrArg Complex.re hov
  simpa [overlap, Fin.sum_univ_two, Complex.mul_re, Complex.star_def,
    Complex.normSq_apply] using h

private def unitaryBallEquiv (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) : ChartBall ≃ ChartBall where
  toFun z := ⟨U.mulVec z.val, by rw [unitary_normSq U hU]; exact z.property⟩
  invFun z := ⟨U.conjTranspose.mulVec z.val, by
    rw [unitary_normSq U.conjTranspose (by simpa using mul_eq_one_comm.mp hU)]
    exact z.property⟩
  left_inv z := by
    apply Subtype.ext
    change U.conjTranspose.mulVec (U.mulVec z.val) = z.val
    rw [mulVec_mulVec, hU, one_mulVec]
  right_inv z := by
    apply Subtype.ext
    change U.mulVec (U.conjTranspose.mulVec z.val) = z.val
    rw [mulVec_mulVec, mul_eq_one_comm.mp hU, one_mulVec]

/-- The shared quarter return supplies its own bijection of the ball; domain
closure is proved from that calculated return, rather than postulated. -/
-- Review role: BRIDGE | GlobalReturnRealization.ballEquiv
def ballEquiv (δ : ℂ) (ν : Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) : ChartBall ≃ ChartBall :=
  unitaryBallEquiv (sharedReturn δ ν) (sharedReturn_unitary δ ν hδ hν)

/-- The induced ball label map uses exactly the same shared matrix. -/
-- Review role: BRIDGE | GlobalReturnRealization.ball_coordinates
theorem ball_coordinates (δ : ℂ) (ν : Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) (z : ChartBall) :
    (ballEquiv δ ν hδ hν z).val = (sharedReturn δ ν).mulVec z.val := rfl

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

variable (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    (coord : X → Vec) (f : X ≃ X)
    (hcoord : ∀ x, coord (f x) = (sharedReturn δ ν).mulVec (coord x))
    (hK : ∀ z w, RKHS.kernel H z w 1 = kernel compact 3 (coord z) (coord w))

include hδ hν hcoord in
/-- The inverse domain action has the inverse coordinate matrix, as a result
of the forward coordinate formula and the calculated unitary return. -/
-- Review role: BRIDGE | GlobalReturnRealization.inverse_coordinates
theorem inverse_coordinates (x : X) :
    coord (f.symm x) = (sharedReturn δ ν).conjTranspose.mulVec (coord x) := by
  have h := congrArg ((sharedReturn δ ν).conjTranspose.mulVec) (hcoord (f.symm x))
  rw [f.apply_symm_apply, mulVec_mulVec, sharedReturn_unitary δ ν hδ hν,
    one_mulVec] at h
  exact h.symm

include hδ hν hcoord hK in
/-- The label covariance is calculated from the SAME shared return and the
single supplied analytic realization of the maintained kernel. -/
-- Review role: BRIDGE | GlobalReturnRealization.kernel_covariance
theorem kernel_covariance (z w : X) :
    RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1 := by
  rw [hK, hK, hcoord, hcoord]
  exact kernel_unitary_invariant compact 3 _ (sharedReturn_unitary δ ν hδ hν) _ _

include hδ hν hcoord hK in
private theorem weighted_covariance (z w : X) :
    (1 : ℂ) * star (1 : ℂ) * RKHS.kernel H (f z) (f w) 1 =
      RKHS.kernel H z w 1 := by
  simpa using kernel_covariance compact δ ν hδ hν coord f hcoord hK z w

/-- Construct the completed operator from the calculated images of all kernel
sections. The stabilizer's determinant-one character is one; no rescaling is
introduced to obtain reproduction. -/
-- Review role: BRIDGE | GlobalReturnRealization.sectionOperator
def sectionOperator : H ≃ₗᵢ[ℂ] H :=
  DRK.KernelSectionExtension.weightedUnitary f (fun _ => 1) f.surjective
    (fun _ => one_ne_zero) (weighted_covariance compact δ ν hδ hν coord f hcoord hK)

/-- The existing datum-realization interface uses the same kernel evaluator
restricted to X. There is no second maintained kernel. -/
-- Review role: BRIDGE | GlobalReturnRealization.kernelRealization
def kernelRealization (Index : Type*) :
    DRK.KernelRealization (proposal compact Index δ ν) H X where
  evaluate := fun k z w => k (coord z) (coord w)
  maintained := fun z w => (hK z w).symm

/-- The completed operator agrees with the shared transport on every kernel
section, including all labels in the supplied analytic domain. -/
-- Review role: BRIDGE | GlobalReturnRealization.sectionOperator_section
theorem sectionOperator_section (x : X) :
    sectionOperator compact δ ν hδ hν coord f hcoord hK (RKHS.kerFun H x 1) =
      RKHS.kerFun H (f x) 1 := by
  simpa [sectionOperator] using
    DRK.KernelSectionExtension.weightedUnitary_section f (fun _ => (1 : ℂ))
      f.surjective (fun _ => one_ne_zero)
      (weighted_covariance compact δ ν hδ hν coord f hcoord hK) x

/-- The constructed full RKHS operator is the same inverse pullback on EVERY
section. No independent function action has to be identified afterward. -/
-- Review role: BRIDGE | GlobalReturnRealization.sectionOperator_apply
theorem sectionOperator_apply (a : H) (x : X) :
    (sectionOperator compact δ ν hδ hν coord f hcoord hK a) x = a (f.symm x) := by
  simpa [sectionOperator] using
    DRK.KernelSectionExtension.weightedUnitary_apply f (fun _ => (1 : ℂ))
      (fun _ => one_ne_zero)
      (weighted_covariance compact δ ν hδ hν coord f hcoord hK) a x

/-- The actual calculated first component of the admitted whole-state return,
evaluated on X, equals the Gram return of the constructed section operator. -/
-- Review role: BRIDGE | GlobalReturnRealization.returnedKernel_eq_gramReturn
theorem returnedKernel_eq_gramReturn (Index : Type*) {s : State compact Index}
    (hs : Admitted compact Index δ ν s) (z w : X) :
    (kernelRealization compact δ ν coord hK Index).evaluate
        (returnedKernel compact Index δ ν s) z w =
      DRK.WholeStateResponse.gramReturn
        (sectionOperator compact δ ν hδ hν coord f hcoord hK).toLinearIsometry.toContinuousLinearMap
        z w := by
  change returnedKernel compact Index δ ν s (coord z) (coord w) =
    ⟪sectionOperator compact δ ν hδ hν coord f hcoord hK (RKHS.kerFun H z 1),
      sectionOperator compact δ ν hδ hν coord f hcoord hK (RKHS.kerFun H w 1)⟫_ℂ
  rw [exact_kernel_return compact Index δ ν hδ hν hs,
    sectionOperator_section, sectionOperator_section, RKHS.kerFun_inner, RKHS.kerFun_apply]
  rw [kernel_covariance compact δ ν hδ hν coord f hcoord hK, hK]
  simp

/-- Every represented indexed content component of the actual successor is
the SAME completed section operator applied to its prior section. This uses
the actual successor definition, with no supplied action formula or admission
premise; admission is needed only for the first-component exactness above. -/
-- Review role: BRIDGE | GlobalReturnRealization.actual_successor_content
theorem actual_successor_content (Index : Type*) (s : State compact Index)
    (i : Index) (a : H) (ha : ∀ x, a x = (s.content i : Section) (coord x)) (x : X) :
    (sectionOperator compact δ ν hδ hν coord f hcoord hK a) x =
      (((proposal compact Index δ ν).successor s).content i : Section) (coord x) := by
  rw [sectionOperator_apply, ha, inverse_coordinates δ ν hδ hν coord f hcoord]
  rfl

/-- The same completed inverse returns the content representative by forward
evaluation of its label. This is derived from the full operator formula. -/
-- Review role: BRIDGE | GlobalReturnRealization.sectionOperator_symm_apply
theorem sectionOperator_symm_apply (a : H) (x : X) :
    ((sectionOperator compact δ ν hδ hν coord f hcoord hK).symm a) x = a (f x) := by
  have h := sectionOperator_apply compact δ ν hδ hν coord f hcoord hK
    ((sectionOperator compact δ ν hδ hν coord f hcoord hK).symm a) (f x)
  simpa using h.symm

/-- The analytic sector consists of whole states whose indexed algebraic
content restricts to actual sections of this same RKHS. This does not assert
that every totalized affine kernel section belongs to a ball RKHS. -/
-- Review role: SUPPORT | GlobalReturnRealization.representedContent
def representedContent {compact : Bool} {Index : Type*} (coord : X → Vec)
    (s : State compact Index) : Prop :=
  ∀ i, ∃ a : H, ∀ x, a x = (s.content i : Section) (coord x)

include hδ hν hcoord hK in
/-- Representability is preserved both forward and backward by the actual
successor. The backward calculation uses the inverse of the SAME operator. -/
-- Review role: BRIDGE | GlobalReturnRealization.represented_successor_iff
theorem represented_successor_iff (Index : Type*) (s : State compact Index) :
    representedContent (H := H) coord ((proposal compact Index δ ν).successor s) ↔
      representedContent (H := H) coord s := by
  constructor
  · intro hs i
    obtain ⟨a, ha⟩ := hs i
    refine ⟨(sectionOperator compact δ ν hδ hν coord f hcoord hK).symm a, ?_⟩
    intro x
    rw [sectionOperator_symm_apply, ha]
    change (s.content i : Section) ((sharedReturn δ ν).conjTranspose.mulVec (coord (f x))) = _
    rw [hcoord, mulVec_mulVec, sharedReturn_unitary δ ν hδ hν, one_mulVec]
  · intro hs i
    obtain ⟨a, ha⟩ := hs i
    exact ⟨sectionOperator compact δ ν hδ hν coord f hcoord hK a,
      actual_successor_content compact δ ν hδ hν coord f hcoord hK Index s i a ha⟩

/-- Refine admission to the actual analytic content sector without changing
the proposal, kernel, action, or successor. Predecessors remain in this sector
by the proved backward representability calculation. -/
-- Review role: BRIDGE | GlobalReturnRealization.analyticDomain
def analyticDomain (Index : Type*) : (proposal compact Index δ ν).AdmittedDomain where
  admitted s := Admitted compact Index δ ν s ∧ representedContent (H := H) coord s
  wellDefined := fun hs => (domain compact Index δ ν hδ hν).wellDefined hs.1
  carries := fun hs => (domain compact Index δ ν hδ hν).carries hs.1
  prior := fun {s} hs => by
    obtain ⟨p, hp, hout⟩ := (domain compact Index δ ν hδ hν).prior hs.1
    refine ⟨p, ⟨hp, ?_⟩, hout⟩
    apply (represented_successor_iff compact δ ν hδ hν coord f hcoord hK Index p).mp
    rw [(proposal compact Index δ ν).successor_of_output hout]
    exact hs.2

/-- The analytic sector is nonempty and reproduces recursively under the
unchanged shared return. Zero indexed content gives a represented seed; the
carried unit frame remains nonzero additional whole-state content. -/
-- Review role: BRIDGE | GlobalReturnRealization.analyticBranch
theorem analyticBranch (Index : Type*) :
    (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).ReproductiveBranch where
  nonempty := by
    refine ⟨seedState compact Index δ ν, ⟨rfl, ⟨hδ, hν⟩, rfl⟩, ?_⟩
    intro i
    refine ⟨0, ?_⟩
    intro x
    simp [seedState]
  continues := fun {s} hs => by
    obtain ⟨t, ht⟩ := (branch compact Index δ ν hδ hν).continues hs.1
    refine ⟨t, hs, ht.2.1, ht.2.2, ?_⟩
    rw [← (proposal compact Index δ ν).successor_of_output ht.2.1]
    exact (represented_successor_iff compact δ ν hδ hν coord f hcoord hK Index s).mpr hs.2

/-- Admission in the analytic sector supplies every content representative;
its actual produced content is computed by the same completed operator. -/
-- Review role: BRIDGE | GlobalReturnRealization.admitted_content_transport
theorem admitted_content_transport (Index : Type*) {s : State compact Index}
    (hs : (analyticDomain compact δ ν hδ hν coord f hcoord hK Index).admitted s)
    (i : Index) :
    ∃ a : H, (∀ x, a x = (s.content i : Section) (coord x)) ∧
      ∀ x, (sectionOperator compact δ ν hδ hν coord f hcoord hK a) x =
        (((proposal compact Index δ ν).successor s).content i : Section) (coord x) := by
  obtain ⟨a, ha⟩ := hs.2 i
  exact ⟨a, ha, actual_successor_content compact δ ν hδ hν coord f hcoord hK Index s i a ha⟩

section Ball

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] [RKHS ℂ B ChartBall ℂ]
    (hBall : ∀ z w : ChartBall,
      RKHS.kernel B z w 1 = kernel false 3 z.val w.val)

/-- The ball specialization supplies its own coordinate action. Only the
analytic RKHS realization remains explicit, as it must for this adapter. -/
-- Review role: BRIDGE | GlobalReturnRealization.ballSectionOperator
def ballSectionOperator : B ≃ₗᵢ[ℂ] B :=
  sectionOperator false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
    (ball_coordinates δ ν hδ hν) hBall

/-- On the actual noncompact ball, the constructed section operator represents
the content of the SAME whole-state successor without a label-action input. -/
-- Review role: BRIDGE | GlobalReturnRealization.ball_actual_successor_content
theorem ball_actual_successor_content (Index : Type*) (s : State false Index)
    (i : Index) (a : B) (ha : ∀ x : ChartBall, a x = (s.content i : Section) x.val)
    (x : ChartBall) :
    (ballSectionOperator δ ν hδ hν hBall a) x =
      (((proposal false Index δ ν).successor s).content i : Section) x.val :=
  actual_successor_content false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
    (ball_coordinates δ ν hδ hν) hBall Index s i a ha x

end Ball

end Drk.FPL.GlobalReturnRealization
