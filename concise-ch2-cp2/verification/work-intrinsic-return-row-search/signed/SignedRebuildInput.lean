import SignedRebuild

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

open Concise.ContactInput (edgeReturn)

/-- Agreement of the contact relation and a single common unit name
    suffice. The carrier is fixed and equality is tested entry by entry. -/
theorem hs_rebuild_unique (d : Equivalent (Links K) (Links U))
    (k : hs_unit K e) (u : hs_unit U e)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z)
    (other : ∀ x y z, hs_rebuild U x y z ↔ U x y z) :
    ∀ x y z, K x y z ↔ U x y z := by
  have live {T : X → X → X → Prop} (one : hs_unit T e) : ∃ x y z, T x y z := by
    obtain ⟨a,h⟩ := one
    exact ⟨a,a,e,h a⟩
  have a := hs_rebuild_fixed.mpr ⟨live k,fixed⟩
  have b := hs_rebuild_fixed.mpr ⟨live u,other⟩
  rcases hs_face_at a k with ⟨off,s⟩|⟨on,s⟩
  · have t := (hs_face_at b u).resolve_right (fun r => off ((d e e).mpr r.1))
    exact (rax_same_mark s ((hs_input_faces t.2).mpr (.inl d))).1
  have t := (hs_face_at b u).resolve_left (fun r => r.1 ((d e e).mp on))
  exact (rax_same_mark s ((hs_input_faces t.2).mpr (.inr d))).2

/-- Exact existence and uniqueness on a specified relation and unit.
    The domain of this statement is precisely the marked geometry. -/
theorem hs_rebuild_at :
    rw_at Q e ↔ ∃ K, Equivalent Q (Links K) ∧ hs_unit K e ∧
      (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
      ∀ U, Equivalent Q (Links U) → hs_unit U e →
        (∀ x y z, hs_rebuild U x y z ↔ U x y z) →
        ∀ x y z, K x y z ↔ U x y z := by
  constructor
  · rintro ⟨o,f,M,D,P,w⟩
    have build {T : X → X → X → Prop} (d : Equivalent Q (Links T))
        (one : hs_unit T e) (h : hs_face T) :
        ∃ K, Equivalent Q (Links K) ∧ hs_unit K e ∧
          (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
          ∀ U, Equivalent Q (Links U) → hs_unit U e →
            (∀ x y z, hs_rebuild U x y z ↔ U x y z) →
            ∀ x y z, K x y z ↔ U x y z :=
      ⟨T,d,one,hs_rebuild_kept h,fun _ g v =>
        hs_rebuild_unique (fun x y => (d x y).symm.trans (g x y)) one v (hs_rebuild_kept h)⟩
    have sol := hs_lengths_solution w
    rcases (hs_input_faces sol).mp sol with d|d
    · exact build d ((hs_common_unit sol).1.mpr am_refl) (hs_face_of sol).1
    exact build d ((hs_common_unit sol).2.mpr am_refl) (hs_face_of sol).2
  rintro ⟨K,d,u,fixed,_⟩
  have live : ∃ x y z, K x y z := by
    obtain ⟨a,h⟩ := u
    exact ⟨a,a,e,h a⟩
  rcases hs_face_at (hs_rebuild_fixed.mpr ⟨live,fixed⟩) u with ⟨_,s⟩|⟨_,s⟩
  · exact (hs_literal_solution.mp ((hs_input_faces s).mpr (.inl d))).1
  exact (hs_literal_solution.mp ((hs_input_faces s).mpr (.inr d))).1

theorem hs_rebuild_input :
    edgeReturn Q ↔ ∃ K, Equivalent Q (Links K) ∧ (∃ x y z, K x y z) ∧
      (∀ x y z, hs_rebuild K x y z ↔ K x y z) := by
  constructor
  · intro h
    obtain ⟨K,k,d⟩ := hs_face_input.mp h
    exact ⟨K,d,hs_rebuild_fixed.mp k⟩
  rintro ⟨K,d,h⟩
  exact hs_face_input.mpr ⟨K,hs_rebuild_fixed.mpr h,d⟩

#print axioms hs_rebuild_unique
#print axioms hs_rebuild_at
#print axioms hs_rebuild_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
