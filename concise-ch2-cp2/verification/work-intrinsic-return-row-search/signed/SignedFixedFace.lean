import SignedResolve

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

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


/-- Resolution preserves the decoded incidence. It also recovers
    an ordered solution at the original mark. -/
theorem hs_resolve_solution (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    Equivalent (Links K) (Links (hs_resolve K)) ∧
    ((¬ Links K e e ∧ rax_solution (Links K) e (hs_resolve K) (hs_mate (hs_resolve K))) ∨
     (Links K e e ∧ rax_solution (Links K) e (hs_mate (hs_resolve K)) (hs_resolve K))) := by
  have c := hs_resolve_read w p h
  have q := (rpb_realizes w).1
  have d := (hs_response_admission w q c).mpr ((rax_admission w).mpr (raq_canonical w))
  refine ⟨d,?_⟩
  rcases hs_full_observation w q c d with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,hs_literal_solution.mpr ⟨⟨o,f,M,D,P,w⟩,k⟩⟩
  exact .inr ⟨on,hs_literal_solution.mpr ⟨⟨o,f,M,D,P,w⟩,l⟩⟩

theorem hs_resolve_valid (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    hs_face (hs_resolve K) ∧ hs_unit (hs_resolve K) e := by
  rcases (hs_resolve_solution w p h).2 with ⟨_,s⟩|⟨_,s⟩
  · exact ⟨(hs_face_of s).1,(hs_common_unit s).1.mpr am_refl⟩
  exact ⟨(hs_face_of s).2,(hs_common_unit s).2.mpr am_refl⟩

/-- Uniqueness on a fixed type with the specified incidence and unit.
    The comparison table may have a different presentation. -/
theorem hs_resolve_unique (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K)
    (v : hs_face L) (u : hs_unit L e) (d : Equivalent (Links K) (Links L)) :
    (∀ x y z, hs_resolve K x y z ↔ L x y z) ∧
    (∀ x y z, hs_mate (hs_resolve K) x y z ↔ hs_mate L x y z) := by
  have s := (hs_resolve_solution w p h).2
  rcases hs_face_at v u with ⟨off,t⟩|⟨on,t⟩
  · have a := s.resolve_right (fun b => off ((d e e).mp b.1))
    exact rax_same_mark a.2 ((hs_input_faces t).mpr (.inl d))
  have b := s.resolve_left (fun a => a.1 ((d e e).mpr on))
  obtain ⟨l,k⟩ := rax_same_mark b.2 ((hs_input_faces t).mpr (.inr d))
  exact ⟨k,l⟩

theorem hs_resolve_fixed (v : hs_face K) : ∀ x y z, hs_resolve K x y z ↔ K x y z := by
  obtain ⟨e,u⟩ := hs_face_unit v
  obtain ⟨o,f,M,D,P,Z,w,p,c⟩ := hs_face_channel v u
  exact (hs_resolve_unique w p (hs_forget_direction c) v u (fun _ _ => Iff.rfl)).1

theorem hs_resolve_twice (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    ∀ x y z, hs_resolve (hs_resolve K) x y z ↔ hs_resolve K x y z :=
  hs_resolve_fixed (hs_resolve_valid w p h).1

/-- On the unlabelled response domain, fixed tables are exactly the
    original valid faces. There is no imposed sign or cycle test. -/
theorem hs_fixed_face (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    hs_face K ↔ ∀ x y z, hs_resolve K x y z ↔ K x y z := by
  refine ⟨hs_resolve_fixed,?_⟩
  intro eq
  have c := hs_channel_transfer (K := K) (hs_resolve_read w p h) (fun x y z => (eq x y z).symm)
  exact hs_single_channel.mpr ⟨e,o,f,M,D,P,_,w,(rpb_realizes w).1,c⟩

/-- The supplied response itself is admitted precisely on these fixed
    tables. Another presentation cannot rescue a switched response. -/
theorem hs_fixed_admission (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    hs_face K ↔ rax_admits (Links K) e Z := by
  constructor
  · intro v
    have g := hs_channel_transfer (K := K) (hs_resolve_read w p h)
      (fun x y z => (hs_resolve_fixed v x y z).symm)
    obtain ⟨x,hx,nx⟩ := rball_nonzero w
    obtain ⟨t,k⟩ := hs_either_total w p h x x
    have out := (hs_diagonal_out w hx nx (hs_standard_cell w g k)).2.1
    exact (hs_interior_test w p h (fun _ _ => Iff.rfl) hx nx k).2.1.mpr out
  intro a
  have c := (hs_either_cases w p h (fun _ _ => Iff.rfl)).resolve_right (fun r => r.1 a)
  exact hs_single_channel.mpr ⟨e,o,f,M,D,P,Z,w,p,c.1⟩

#print axioms hs_resolve_solution
#print axioms hs_resolve_valid
#print axioms hs_resolve_unique
#print axioms hs_resolve_fixed
#print axioms hs_resolve_twice
#print axioms hs_fixed_face
#print axioms hs_fixed_admission
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
