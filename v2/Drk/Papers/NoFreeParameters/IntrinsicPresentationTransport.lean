import Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor
import Drk.Papers.NoFreeParameters.SectionPresentationTransport

/-!
Calculated transport of the same intrinsic-pair return in arbitrary dimension.

The represented return is always Q(u,v) = A + trace(A) I. Transporting both
displacements derives G U = U F; neither this equation nor operator covariance
is supplied. The calculation covers the internal kernel, the existing anchor,
every indexed section, and the carried determinant coefficient of the same
raw packet. The latter is multiplied by det Q, separately from the frame's
existing coefficient delta. No determinant-one identity is assumed here.

This is the transport calculation for that represented construction. It does
not manufacture a second displacement from a one-anchor packet or identify an
unspecified DRK action with Q. In particular it introduces no new paired-state
type, admission predicate, scalar normalization, or generic selection claim.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicPresentationTransport

open Matrix CommutatorSelection IntrinsicGeneratorRecursion
open KernelSectionTransport SymmetricCandidateStates

variable {n : ℕ} {Index : Type*}

/-- The same internal kernel is evaluated through the represented return. -/
-- Review role: SUPPORT | IntrinsicPresentationTransport.returnedKernel
def returnedKernel (u v : Vec n) (s : Packet n Index) : Kernel n :=
  fun z w => s.kernelIn ((tangentGenerator u v).mulVec z)
    ((tangentGenerator u v).mulVec w)

/-- Every field uses one represented return; det Q transports the pre-existing
frame coefficient rather than being identified with that coefficient. -/
-- Review role: SUPPORT | IntrinsicPresentationTransport.intrinsicStep
def intrinsicStep (u v : Vec n) (s : Packet n Index) : Packet n Index where
  kernelIn := returnedKernel u v s
  determinantPhase := (tangentGenerator u v).det * s.determinantPhase
  anchor := (tangentGenerator u v).mulVec s.anchor
  content := fun i => pullback (tangentGenerator u v) (s.content i)

/-- Conjugacy is computed from the transported pair, retaining the trace term. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_return_conjugacy
theorem intrinsic_return_conjugacy (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) :
    tangentGenerator (U.mulVec u) (U.mulVec v) =
      U * tangentGenerator u v * U.conjTranspose :=
  tangentGenerator_covariance U hU u v

/-- The F/G compatibility needed by integral presentations is a result. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_return_intertwines
theorem intrinsic_return_intertwines (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) :
    tangentGenerator (U.mulVec u) (U.mulVec v) * U = U * tangentGenerator u v := by
  rw [intrinsic_return_conjugacy U hU, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- The actual label maps obey G(Uw)=U(Fw) for every label. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_label_conjugacy
theorem intrinsic_label_conjugacy (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v w : Vec n) :
    (tangentGenerator (U.mulVec u) (U.mulVec v)).mulVec (U.mulVec w) =
      U.mulVec ((tangentGenerator u v).mulVec w) := by
  simp only [Matrix.mulVec_mulVec, intrinsic_return_intertwines U hU]

/-- On any injective coordinate realization the represented domain maps obey
the same conjugacy. This supplies the F/G equation used by integral adapters
from the coordinate calculation, rather than requesting it independently. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_domain_conjugacy
theorem intrinsic_domain_conjugacy {X : Type*}
    (coord : X → Vec n) (hcoord : Function.Injective coord)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Vec n) (F G V : X → X)
    (hF : ∀ w, coord (F w) = (tangentGenerator u v).mulVec (coord w))
    (hG : ∀ w, coord (G w) =
      (tangentGenerator (U.mulVec u) (U.mulVec v)).mulVec (coord w))
    (hV : ∀ w, coord (V w) = U.mulVec (coord w)) (w : X) :
    G (V w) = V (F w) := by
  apply hcoord
  simp only [hG, hV, hF]
  exact intrinsic_label_conjugacy U hU u v (coord w)

/-- Covariance holds for every carried section function, not only an axis
marker or finite test set. No supplied section-covariance equation is used. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_section_covariance
theorem intrinsic_section_covariance (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) (f : Section n) :
    pullback (tangentGenerator (U.mulVec u) (U.mulVec v)) (pullback U f) =
      pullback U (pullback (tangentGenerator u v) f) := by
  ext z
  change f (U.conjTranspose.mulVec
    ((tangentGenerator (U.mulVec u) (U.mulVec v)).conjTranspose.mulVec z)) =
    f ((tangentGenerator u v).conjTranspose.mulVec (U.conjTranspose.mulVec z))
  simp only [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
    intrinsic_return_intertwines U hU]

/-- Allowedness is supplied by the independently proved input-expansion
transport. Evaluating all those moved labels with the recomputed intrinsic
return derives presentation covariance without a conjugacy hypothesis. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_presentation_covariance
theorem intrinsic_presentation_covariance (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Vec n) (s : Packet n Index)
    (e : SectionPresentationTransport.Presentation compact p s) (i : Index) :
    SectionPresentationTransport.evaluate compact p
        (tangentGenerator (U.mulVec u) (U.mulVec v)) ((transport U s).content i)
        (SectionPresentationTransport.transportPresentation compact p U s e i) =
      pullback U (SectionPresentationTransport.evaluate compact p
        (tangentGenerator u v) (s.content i) (e i)) :=
  SectionPresentationTransport.presentation_evaluation_covariant compact p
    (tangentGenerator u v) (tangentGenerator (U.mulVec u) (U.mulVec v)) U
    (intrinsic_return_intertwines U hU u v) s e
    (SectionPresentationTransport.transportPresentation compact p U s e) i

/-- The reindexed expansion belongs to the SAME fixed packet. Its evaluated
return still uses both transported displacement vectors; packet fixedness alone
does not identify that return with the original matrix. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_fixed_input_presentation_covariance
theorem intrinsic_fixed_input_presentation_covariance (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Vec n) (s : Packet n Index) (hfix : transport U s = s)
    (e : SectionPresentationTransport.Presentation compact p s) (i : Index) :
    SectionPresentationTransport.evaluate compact p
        (tangentGenerator (U.mulVec u) (U.mulVec v)) (s.content i)
        (SectionPresentationTransport.fixedPresentationEquiv compact p U hU s hfix e i) =
      pullback U (SectionPresentationTransport.evaluate compact p
        (tangentGenerator u v) (s.content i) (e i)) := by
  have hc : pullback U (s.content i) = s.content i :=
    congrArg (fun t : Packet n Index => t.content i) hfix
  rw [SectionPresentationTransport.evaluate_eq_pullback,
    SectionPresentationTransport.evaluate_eq_pullback]
  calc
    _ = pullback (tangentGenerator (U.mulVec u) (U.mulVec v))
        (pullback U (s.content i)) := congrArg _ hc.symm
    _ = _ := intrinsic_section_covariance U hU u v (s.content i)

/-- Covariance of the returned internal field is calculated on the same raw
packet. No canonical-kernel identification or exact-return premise is needed. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_returned_kernel_covariance
theorem intrinsic_returned_kernel_covariance (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) (s : Packet n Index) :
    returnedKernel (U.mulVec u) (U.mulVec v) (transport U s) =
      fun z w => returnedKernel u v s (U.conjTranspose.mulVec z)
        (U.conjTranspose.mulVec w) := by
  funext z w
  have hleft : U.conjTranspose * tangentGenerator (U.mulVec u) (U.mulVec v) =
      tangentGenerator u v * U.conjTranspose := by
    rw [intrinsic_return_conjugacy U hU]
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [returnedKernel, transport, Matrix.mulVec_mulVec, hleft]

/-- Frame-coordinate change does not alter the transport determinant. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_transport_determinant
theorem intrinsic_transport_determinant (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) :
    (tangentGenerator (U.mulVec u) (U.mulVec v)).det = (tangentGenerator u v).det := by
  have hdet : U.conjTranspose.det * U.det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [intrinsic_return_conjugacy U hU, Matrix.det_mul, Matrix.det_mul]
  calc
    U.det * (tangentGenerator u v).det * U.conjTranspose.det =
        (tangentGenerator u v).det * (U.conjTranspose.det * U.det) := by ring
    _ = _ := by rw [hdet, mul_one]

/-- The frame coefficient and transport determinant remain distinct throughout
the same comparison. Neither coefficient is normalized or reset to one. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_phase_covariance
theorem intrinsic_phase_covariance (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) (s : Packet n Index) :
    (intrinsicStep (U.mulVec u) (U.mulVec v) (transport U s)).determinantPhase =
      (transport U (intrinsicStep u v s)).determinantPhase := by
  simp only [intrinsicStep, transport, intrinsic_transport_determinant U hU]
  ring

/-- One calculated whole-packet covariance identity includes the internal
kernel, determinant coefficient, anchor and all indexed produced sections. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsic_successor_covariance
theorem intrinsic_successor_covariance (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) (s : Packet n Index) :
    intrinsicStep (U.mulVec u) (U.mulVec v) (transport U s) =
      transport U (intrinsicStep u v s) := by
  apply Packet.ext
  · exact intrinsic_returned_kernel_covariance U hU u v s
  · exact intrinsic_phase_covariance U hU u v s
  · exact intrinsic_label_conjugacy U hU u v s.anchor
  · funext i
    exact intrinsic_section_covariance U hU u v (s.content i)

/-- At dimension two this is exactly the already implemented successor, with
its companion calculated from the SAME state's phase and anchor. The existing
transport-determinant-one theorem reduces det(Q) delta to delta; no new phase
or action identification is supplied. Only the section subtype proofs are
forgotten by the existing asPacket map. -/
-- Review role: BRIDGE | IntrinsicPresentationTransport.intrinsicStep_actual_successor
theorem intrinsicStep_actual_successor (compact : Bool)
    (s : GlobalReturnSuccessor.State compact Index)
    (hs : GlobalReturnSuccessor.ValidFrame s) :
    intrinsicStep s.direction (CarriedAnchorFrame.companion s.phase s.direction)
        (IntrinsicPhaseSuccessor.asPacket compact Index s) =
      IntrinsicPhaseSuccessor.asPacket compact Index
        ((IntrinsicPhaseSuccessor.gluedProposal compact Index).successor s) := by
  apply Packet.ext
  · rfl
  · change (GlobalReturnSuccessor.sharedReturn s.phase s.direction).det * s.phase = s.phase
    rw [GlobalReturnSuccessor.sharedReturn_det_one s.phase s.direction hs.1 hs.2, one_mul]
  · rfl
  · rfl

end Drk.FPL.IntrinsicPresentationTransport

-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
