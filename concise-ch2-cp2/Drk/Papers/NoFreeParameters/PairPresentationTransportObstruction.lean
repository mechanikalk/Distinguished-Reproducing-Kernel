import Drk.Papers.NoFreeParameters.IntrinsicPresentationTransport
import Drk.Papers.NoFreeParameters.PresentationDecodedRank

/-!
Calculate the precise distinction between reindexing an allowed input
presentation and transporting the intrinsic pair used to evaluate it.

For a nonzero axial marker, equality of the two evaluated sections is
equivalent to equality of their produced labels. When a unitary fixes the
entering anchor, evaluating with the transported pair gives the same section
exactly when the original produced anchor is fixed. This is a necessary and
sufficient condition, not an assumed presentation-covariance law.

In dimension greater than two a noncollinear pair response supplies a
determinant-one symmetry fixing every field of the axial test packet but
moving the evaluated marker. Every allowed expansion has that same mismatch.
This is an evaluated obstruction to identifying the two same-input events,
not an example of a higher-dimensional admitted branch or a field-neutral
DRK theorem. The existing pair-return theorem can separately supply the
noncollinear response when its exact-return hypotheses hold.
-/

noncomputable section
namespace Drk.FPL.PairPresentationTransportObstruction

open Matrix KernelJetCarrier KernelSectionTransport SymmetricCandidateStates
open CommutatorSelection SectionPresentationTransport IntrinsicPresentationTransport

variable {n : ℕ}

/-- The whole evaluated marker determines the image of its entering anchor.
No derivative is interchanged with a presentation limit. -/
-- Review role: BRIDGE | PairPresentationTransportObstruction.evaluated_marker_eq_iff
theorem evaluated_marker_eq_iff (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F G : Matrix (Fin n) (Fin n) ℂ) (u : Vec n) (r : ℂ) (hr : r ≠ 0)
    (e f : Expansion compact p (kernelSection compact p (r • u))) :
    evaluate compact p F (kernelSection compact p (r • u)) e =
      evaluate compact p G (kernelSection compact p (r • u)) f ↔
      F.mulVec u = G.mulVec u := by
  constructor
  · intro h
    have hlabel := congrArg (SectionFrameReconstruction.labelFromSection p) h
    rw [PresentationDecodedRank.label_of_evaluated_section compact p hp,
      PresentationDecodedRank.label_of_evaluated_section compact p hp,
      Matrix.mulVec_smul, Matrix.mulVec_smul] at hlabel
    exact (smul_right_injective _ hr) hlabel
  · intro h
    rw [evaluate_eq_pullback, evaluate_eq_pullback, pullback_section, pullback_section,
      Matrix.mulVec_smul, Matrix.mulVec_smul, h]

/-- Recomputing the intrinsic pair after input transport agrees with the
original evaluated event precisely when the produced marker label is fixed. -/
-- Review role: MAIN | PairPresentationTransportObstruction.recomputed_marker_eq_iff_fixed
theorem recomputed_marker_eq_iff_fixed (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Vec n) (hfix : U.mulVec u = u) (r : ℂ) (hr : r ≠ 0)
    (e f : Expansion compact p (kernelSection compact p (r • u))) :
    evaluate compact p (tangentGenerator (U.mulVec u) (U.mulVec v))
        (kernelSection compact p (r • u)) e =
      evaluate compact p (tangentGenerator u v) (kernelSection compact p (r • u)) f ↔
      U.mulVec ((tangentGenerator u v).mulVec u) = (tangentGenerator u v).mulVec u := by
  rw [evaluated_marker_eq_iff compact p hp _ _ u r hr]
  have h := intrinsic_label_conjugacy U hU u v u
  rw [hfix] at h
  rw [hfix, h]

/-- Reindexing presentations within the same input does not by itself rotate
their evaluation by a fixed pair. The exact obstruction is the produced label. -/
-- Review role: MAIN | PairPresentationTransportObstruction.fixed_pair_covariance_iff_marker_fixed
theorem fixed_pair_covariance_iff_marker_fixed (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (u v : Vec n) (r : ℂ) (hr : r ≠ 0)
    (e f : Expansion compact p (kernelSection compact p (r • u))) :
    evaluate compact p (tangentGenerator u v) (kernelSection compact p (r • u)) e =
      pullback U (evaluate compact p (tangentGenerator u v)
        (kernelSection compact p (r • u)) f) ↔
      U.mulVec ((tangentGenerator u v).mulVec u) = (tangentGenerator u v).mulVec u := by
  rw [evaluate_eq_pullback, evaluate_eq_pullback, pullback_mul]
  have he := evaluated_marker_eq_iff compact p hp (tangentGenerator u v)
    (U * tangentGenerator u v) u r hr e f
  rw [evaluate_eq_pullback, evaluate_eq_pullback, ← Matrix.mulVec_mulVec] at he
  exact he.trans eq_comm

/-- Apply the criterion to the actual reversible reindexing of all indexed
sections of the SAME complete test packet. Allowedness is already proved;
its fixed-pair evaluated covariance is exactly the displayed label condition. -/
-- Review role: MAIN | PairPresentationTransportObstruction.testPacket_reindexing_covariance_iff
theorem testPacket_reindexing_covariance_iff (compact : Bool) (Index : Type*)
    (δ : ℂ) (a : Fin n) (c : Index → ℂ) (v : Vec n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hfix : U.mulVec (coordinateAnchor a) = coordinateAnchor a)
    (e : Presentation compact (n + 1) (testPacket compact n Index δ a c))
    (i : Index) (hi : c i ≠ 0) :
    evaluate compact (n + 1) (tangentGenerator (coordinateAnchor a) v)
        ((testPacket compact n Index δ a c).content i)
        (testPacketPresentationEquiv compact Index δ a c U hU hdet hfix e i) =
      pullback U (evaluate compact (n + 1) (tangentGenerator (coordinateAnchor a) v)
        ((testPacket compact n Index δ a c).content i) (e i)) ↔
      U.mulVec ((tangentGenerator (coordinateAnchor a) v).mulVec (coordinateAnchor a)) =
        (tangentGenerator (coordinateAnchor a) v).mulVec (coordinateAnchor a) :=
  fixed_pair_covariance_iff_marker_fixed compact (n + 1) (by omega)
    U (coordinateAnchor a) v (c i) hi
    (testPacketPresentationEquiv compact Index δ a c U hU hdet hfix e i) (e i)

/-- If transport changes the produced label while fixing the first
displacement, it necessarily changes the second displacement used to
evaluate the intrinsic event. -/
-- Review role: BRIDGE | PairPresentationTransportObstruction.second_displacement_moves
theorem second_displacement_moves (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (u v : Vec n) (hfix : U.mulVec u = u)
    (hmove : U.mulVec ((tangentGenerator u v).mulVec u) ≠
      (tangentGenerator u v).mulVec u) : U.mulVec v ≠ v := by
  intro hv
  apply hmove
  have h := intrinsic_label_conjugacy U hU u v u
  rw [hfix, hv] at h
  exact h.symm

/-- A noncollinear calculated response yields an exact finite-stage
mismatch while every field of the original axial packet is fixed. It holds
for every two allowed expansions; choosing another expansion cannot fix it. -/
-- Review role: MAIN | PairPresentationTransportObstruction.higher_dimension_evaluated_mismatch
theorem higher_dimension_evaluated_mismatch (compact : Bool) (hn : 2 < n)
    (Index : Type*) (δ : ℂ) (a : Fin n) (c : Index → ℂ) (v : Vec n)
    (hnon : ¬ ∃ lam : ℂ, (tangentGenerator (coordinateAnchor a) v).mulVec
      (coordinateAnchor a) = lam • coordinateAnchor a)
    (r : ℂ) (hr : r ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      transport U (testPacket compact n Index δ a c) = testPacket compact n Index δ a c ∧
      U.mulVec v ≠ v ∧
      ∀ e f : Expansion compact (n + 1)
          (kernelSection compact (n + 1) (r • coordinateAnchor a)),
        evaluate compact (n + 1) (tangentGenerator (coordinateAnchor a) v)
            (kernelSection compact (n + 1) (r • coordinateAnchor a)) e ≠
          pullback U (evaluate compact (n + 1) (tangentGenerator (coordinateAnchor a) v)
            (kernelSection compact (n + 1) (r • coordinateAnchor a)) f) := by
  classical
  let w := (tangentGenerator (coordinateAnchor a) v).mulVec (coordinateAnchor a)
  let z := w - w a • coordinateAnchor a
  have hza : z a = 0 := by simp [z, coordinateAnchor]
  have hz : z ≠ 0 := by
    intro hzero
    exact hnon ⟨w a, sub_eq_zero.mp hzero⟩
  obtain ⟨U, hU, hdet, hfix, hpacket, hmove⟩ :=
    higher_dimension_packet_obstruction compact hn Index δ a c z hza hz
  have hmovew : U.mulVec w ≠ w := by
    intro heq
    apply hmove
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hfix, heq]
  refine ⟨U, hU, hdet, hfix, hpacket,
    second_displacement_moves U hU (coordinateAnchor a) v hfix hmovew, ?_⟩
  intro e f heq
  exact hmovew ((fixed_pair_covariance_iff_marker_fixed compact (n + 1) (by omega)
    U (coordinateAnchor a) v r hr e f).mp heq)

end Drk.FPL.PairPresentationTransportObstruction
