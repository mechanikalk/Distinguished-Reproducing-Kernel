import RHCalibrationDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- Equation (4) is symmetric, even when the input relation is directed. -/
theorem local_incidence (h : Contact.A Q k x) : Contact.A Q x k := by
  rcases h with row|miss
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,xt,kt⟩ => miss ⟨t,kt,xt⟩)

/-- If reading (4) by (5) and reconstructing the directions returns
    exactly (4), the whole-row readings are precisely the universal points. -/
theorem local_full_direction
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    CalFull (Contact.Agree Q) x ↔ ∀ k, Contact.A Q k x := by
  constructor
  · exact fun full k => (back k x).mpr (.inl full)
  intro all u v same
  exact (Contact.whole Q u v).mp (fun t => same t (local_incidence (all t)))

/-- The only input is equality on return from (5) to (4).
    Two references in the same direction give the same reading
    unless one of them already reads the entire row. -/
theorem local_direction_classes
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    Contact.A Q k x ↔ CalFull (Contact.Agree Q) x ∨ CalFull (Contact.Agree Q) k ∨
      ∀ u v, Contact.Agree Q k u v ↔ Contact.Agree Q x u v := by
  constructor
  · intro hit
    rcases (back k x).mp hit with full|left
    · exact .inl full
    rcases (back x k).mp (local_incidence hit) with full|right
    · exact .inr (.inl full)
    exact .inr (.inr fun u v => ⟨left u v,right u v⟩)
  rintro (full|full|same)
  · exact (back k x).mpr (.inl full)
  · exact local_incidence ((back x k).mpr (.inl full))
  exact (back k x).mpr (.inr fun u v => (same u v).mp)

/-- A common point forces coincidence of the two directions,
    with all three whole-row exceptions made explicit. -/
theorem local_direction_intersection
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (hx : Contact.A Q k x) (hx' : Contact.A Q l x) :
    CalFull (Contact.Agree Q) x ∨ CalFull (Contact.Agree Q) k ∨
    CalFull (Contact.Agree Q) l ∨ ∀ t, Contact.A Q k t ↔ Contact.A Q l t := by
  rcases (local_direction_classes back).mp hx with full|full|a
  · exact .inl full
  · exact .inr (.inl full)
  rcases (local_direction_classes back).mp hx' with full|full|b
  · exact .inl full
  · exact .inr (.inr (.inl full))
  refine .inr (.inr (.inr fun t => (back k t).trans (Iff.trans ?_ (back l t).symm)))
  constructor
  · exact fun h => h.imp (fun p => p) (fun r u v s => r u v ((a u v).mpr ((b u v).mp s)))
  exact fun h => h.imp (fun p => p) (fun r u v s => r u v ((b u v).mpr ((a u v).mp s)))

#print axioms local_incidence
#print axioms local_full_direction
#print axioms local_direction_classes
#print axioms local_direction_intersection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
