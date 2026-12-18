import RHGermClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Substitute the entering link. None of the observations made
    at the returned endpoint needs to change. -/
theorem contactlaw_entry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (link : PairLink Q r k r y) (kt : Q k t) : Q y t := by
  obtain ⟨o,d,z,a,u,blank,left,rest⟩ := (h r k t k).mp kt
  exact (h r y t k).mpr
    ⟨o,d,z,a,u,blank,recenter_join (recenter_rev link) left,rest⟩

theorem contactlaw_row (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (link : PairLink Q r k r y) :
    Contact.Row Q k y :=
  fun _ => ⟨contactlaw_entry h link,contactlaw_entry h (recenter_rev link)⟩

/-- Read a contact twice. Row equality changes the first argument
    of the second answer before we read the comparison backwards. -/
theorem contactlaw_symmetry (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ k t, Q k t → Q t k := by
  intro k t kt
  obtain ⟨_,_,z,_,_,_,l,r,tz,_⟩ := (h k k t k).mp kt
  have kz := contactlaw_row h (recenter_join l r)
  obtain ⟨o,d,b,a,u,blank,left,right,zb,rest⟩ := (h t t z t).mp tz
  exact (h t t k t).mpr ⟨o,d,b,a,u,blank,left,right,(kz b).mpr zb,rest⟩

theorem contactlaw_reverse (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨contactlaw_symmetry h,recenter_split.mpr ⟨?_,?_⟩⟩
  · intro x y t yt
    obtain ⟨o,d,_,_,_,blank,left,_⟩ := (h x y t y).mp yt
    exact ⟨o,d,blank,left⟩
  exact fun _ _ _ => contactlaw_row h

#print axioms contactlaw_entry
#print axioms contactlaw_row
#print axioms contactlaw_symmetry
#print axioms contactlaw_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
