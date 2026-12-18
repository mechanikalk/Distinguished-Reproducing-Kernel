import RHSpectralClosure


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

/-- The entering row can be replaced along any link with fixed
    first component, for an arbitrary test at the far endpoint. -/
theorem axisread_row (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (link : PairLink Q x k x y) : Contact.Row Q k y := by
  have go {a b t : X} (l : PairLink Q x a x b) (at' : Q a t) : Q b t := by
    obtain ⟨o,d,z,blank,left,rest⟩ := (h x a t).mp at'
    exact (h x b t).mpr ⟨o,d,z,blank,recenter_join (recenter_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (recenter_rev link)⟩

/-- The endpoint has the input row. Symmetry follows before
    interpreting the extra test. -/
theorem axisread_reverse (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨?_,recenter_split.mpr ⟨?_,fun _ _ _ => axisread_row h⟩⟩
  · intro k t kt
    obtain ⟨_,_,z,_,l,r,tz,_⟩ := (h k k t).mp kt
    have kz := axisread_row h (recenter_join l r)
    obtain ⟨o,d,b,blank,left,right,zb,rest⟩ := (h t t z).mp tz
    exact (h t t k).mpr ⟨o,d,b,blank,left,right,(kz b).mpr zb,rest⟩
  intro x y t yt
  obtain ⟨o,d,_,blank,left,_⟩ := (h x y t).mp yt
  exact ⟨o,d,blank,left⟩

/-- Self-contact survives the change of name. -/
theorem axisread_probe (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (kk : Q k k) (x : X) : ∃ z, Contact.Row Q k z ∧ Q z z ∧ R z x := by
  obtain ⟨_,_,z,_,l,r,kz,test⟩ := (h x k k).mp kk
  have row := axisread_row h (recenter_join l r)
  exact ⟨z,row,(row z).mp kz,test⟩

#print axioms axisread_row
#print axioms axisread_reverse
#print axioms axisread_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
