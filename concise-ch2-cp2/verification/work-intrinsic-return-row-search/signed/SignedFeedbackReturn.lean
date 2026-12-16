import SignedSignalTrace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {Z : X → X → X → X → Prop}
variable {I J : X → Prop} {a' b' c' d' u' v' x' y' z' : X}

/-- Exact recovery of the input contacts calibrates the very response
    whose increments were compared. -/
theorem hs_feedback_admission (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (h : hs_feedback_channel Q e o Z K) (d : Equivalent Q (Links K)) : raq_move Q e o Z := by
  have gap : ¬ Links K o e := fun g => ra_origin w e ((d o e).mpr g)
  have channel := (hs_feedback_gap w p gap).mp h
  exact (rax_admission w).mp ((hs_response_admission w p channel).mp d)

/-- Consequences of a calibrated response. The first sample supplies
    both coefficients. The recurrence is valid even off a terminal path. -/
def hs_signal_rules (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop) :=
  ∀ i x y, Aligned Q e i → ∃ q p t n,
    hs_signal_turn Q e o Z i x y e q ∧ am_star Q e o q p ∧
    IntrinsicSum Q q p t ∧ am_mul Q e o q p n ∧
    (∀ a b, Aligned Q e a → (hs_signal_turn Q e o Z i x y a b ↔ am_mul Q e o q a b)) ∧
    (∀ a b c u v k l m, hs_signal_turn Q e o Z i x y a b → hs_signal_turn Q e o Z i x y b c →
      hs_trace Q e o a u → hs_trace Q e o b v → hs_trace Q e o c k →
      am_mul Q e o n u l → am_mul Q e o t v m → IntrinsicSum Q l k m) ∧
    ∀ u, hs_cut_trace Q e o t n u ↔ ∃ I d a, rd_terminal Q e o d ∧
      hs_follow Q e o (hs_signal_turn Q e o Z i x y) e I d a ∧ hs_trace Q e o a u

theorem hs_signal_from_move (w : rw_marked Q e o f M D P) (rule : raq_move Q e o Z) :
    hs_signal_rules Q e o Z := by
  intro i x y ri
  obtain ⟨q,rq,start,law⟩ := hs_signal_gain w rule ri x y
  obtain ⟨p,rp,qp,_⟩ := am_star_total w rq
  obtain ⟨t,_,qt,_⟩ := ah_sum w rq rp
  obtain ⟨n,qn,_⟩ := am_total w rq p
  exact ⟨q,p,t,n,start,qp,qt,qn,law,
    fun _ _ _ _ _ _ _ _ ab bc => hs_signal_recurrence w rule ri start ab bc qp qt qn,
    fun _ => hs_signal_terminal w rule ri start qp qt qn⟩

/-- Both observations use the same response at any recovered unit. -/
theorem hs_feedback_package (valid : hs_face K) (unit : hs_unit K e) :
    ∃ j b N H J Z, rw_marked (Links K) e j b N H J ∧
      rpb_test (Links K) j Z ∧ hs_channel (Links K) e j Z K ∧
      hs_feedback_channel (Links K) e j Z K ∧ raq_move (Links K) e j Z ∧
      hs_signal_rules (Links K) e j Z := by
  obtain ⟨j,b,N,H,J,Z,w,p,c⟩ := hs_face_channel valid unit
  have h := (hs_feedback_self w p).mpr c
  have rule := hs_feedback_admission w p h (fun _ _ => Iff.rfl)
  exact ⟨j,b,N,H,J,Z,w,p,c,h,rule,hs_signal_from_move w rule⟩

#print axioms hs_feedback_admission
#print axioms hs_signal_rules
#print axioms hs_signal_from_move
#print axioms hs_feedback_package
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
