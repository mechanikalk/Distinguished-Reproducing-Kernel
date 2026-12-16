import SignedFeedbackRatio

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

open Concise.ContactInput (edgeReturn)

/-- The observation only runs the response itself and compares
    displacements. For the second orientation, read backwards at the
    opposite point, keeping the zero convention at a singularity. -/
def hs_feedback_channel (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (¬ Q e e ∧ ∀ x y z, K x y z ↔ hs_feedback Q e o Z x y e z) ∨
  (Q e e ∧ ∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧
    ((Origin Q z ∧ hs_feedback Q e o Z t y e z) ∨ hs_feedback Q e o Z t y z e))

/-- For nonzero response scale the correspondence holds at every
    input to the second observation, including collapsed readings. -/
theorem hs_feedback_area (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (nz : ¬ SameRow Q r o) (x y a b : X) :
    hs_feedback Q e o Z x y a b ↔ rf_reproduce Q (rf_action Q Z x y) a b := by
  obtain ⟨x',rx,_⟩ := am_total w (am_star_axis w rr) x
  obtain ⟨z,h,_⟩ := (ac_total w x' y).1
  exact (hs_feedback_live w p move rr rx h nz).trans
    ((hs_scaled_read w p move rx).trans (raq_second w (raq_link w) (raq_canonical w) h)).symm

theorem hs_feedback_compare (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (nz : ¬ SameRow Q r o) :
    hs_feedback_channel Q e o Z K ↔ hs_channel Q e o Z K := by
  have all := hs_feedback_area w p move rr nz
  have back (x y z) :
      (∃ t, IntrinsicSum Q x t o ∧ ((Origin Q z ∧ hs_feedback Q e o Z t y e z) ∨
        hs_feedback Q e o Z t y z e)) ↔
      ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z := by
    constructor
    · rintro ⟨t,xt,h⟩
      exact ⟨t,xt,h.imp (fun m => ⟨m.1,(all t y e z).mp m.2⟩) (all t y z e).mp⟩
    rintro ⟨t,xt,h⟩
    exact ⟨t,xt,h.imp (fun m => ⟨m.1,(all t y e z).mpr m.2⟩) (all t y z e).mpr⟩
  constructor
  · rintro (⟨off,h⟩|⟨on,h⟩)
    · exact .inl ⟨off,fun x y z => (h x y z).trans (all x y e z)⟩
    exact .inr ⟨on,fun x y z => (h x y z).trans (back x y z)⟩
  rintro (⟨off,h⟩|⟨on,h⟩)
  · exact .inl ⟨off,fun x y z => (h x y z).trans (all x y e z).symm⟩
  exact .inr ⟨on,fun x y z => (h x y z).trans (back x y z).symm⟩

/-- At zero scale both tests give universal contact. The actual
    tables need not agree in this exceptional case. -/
theorem hs_feedback_flat (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (ro : SameRow Q r o)
    (h : hs_feedback_channel Q e o Z K) (x y : X) : Links K x y := by
  have all (u v : X) : K u v e := by
    rcases h with ⟨_,k⟩|⟨_,l⟩
    · exact (k u v e).mpr (hs_feedback_still w p move rr ro u v e)
    obtain ⟨t,ut,_⟩ := (an_group w).inverse u
    exact (l u v e).mpr ⟨t,ut,.inr (hs_feedback_still w p move rr ro t v e)⟩
  exact .inl ⟨e,e,all x y,all e⟩

theorem hs_feedback_gap (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (gap : ¬ Links K a b) :
    hs_feedback_channel Q e o Z K ↔ hs_channel Q e o Z K := by
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  rcases hs_row_cases w r o with ro|nz
  · obtain ⟨t,rt,_⟩ := am_total w (am_star_axis w rr) a
    exact ⟨fun h => (gap (hs_feedback_flat w p move rr ro h a b)).elim,
      fun h => (gap ((hs_scaled_links w p move h rr rt).mpr (.inl ro))).elim⟩
  exact hs_feedback_compare w p move rr nz

/-- In the decoded incidence the blank row already gives the gap. -/
theorem hs_feedback_self (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) :
    hs_feedback_channel (Links K) e o Z K ↔ hs_channel (Links K) e o Z K :=
  hs_feedback_gap w p (ra_origin w e)

theorem hs_feedback_face :
    hs_face K ↔ ∃ e o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_feedback_channel (Links K) e o Z K := by
  refine hs_single_channel.trans ?_
  constructor
  · rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
    exact ⟨e,o,f,M,D,P,Z,w,p,(hs_feedback_self w p).mpr h⟩
  rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
  exact ⟨e,o,f,M,D,P,Z,w,p,(hs_feedback_self w p).mp h⟩

theorem hs_feedback_input :
    edgeReturn Q ↔ ∃ K e o f M D P Z, Equivalent Q (Links K) ∧ rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_feedback_channel (Links K) e o Z K := by
  constructor
  · intro g
    obtain ⟨K,h,d⟩ := hs_face_input.mp g
    obtain ⟨e,o,f,M,D,P,Z,w,p,r⟩ := hs_feedback_face.mp h
    exact ⟨K,e,o,f,M,D,P,Z,d,w,p,r⟩
  rintro ⟨K,e,o,f,M,D,P,Z,d,w,p,r⟩
  exact hs_face_input.mpr ⟨K,hs_feedback_face.mpr ⟨e,o,f,M,D,P,Z,w,p,r⟩,d⟩

#print axioms hs_feedback_channel
#print axioms hs_feedback_area
#print axioms hs_feedback_compare
#print axioms hs_feedback_flat
#print axioms hs_feedback_gap
#print axioms hs_feedback_self
#print axioms hs_feedback_face
#print axioms hs_feedback_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
