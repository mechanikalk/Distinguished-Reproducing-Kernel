import RHRepeatBranches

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


/-- The comparisons with the unit account for the whole next stage.
    Equal child rows can occur only above equal parent rows. -/
theorem repeat_partition (s : rax_solution Q e K L) (loop : Q e e) (n : Nat) :
    (∀ u, Contact.Stage K L (Nat.succ n) u ↔
      ∃ a v, Contact.Stage K L n a ∧ Contact.Opposite K L u v ∧ hs_match K L a e u v) ∧
    (∀ a b u v i j, Contact.Stage K L n a → Contact.Stage K L n b →
      Contact.Opposite K L u i → hs_match K L a e u i →
      Contact.Opposite K L v j → hs_match K L b e v j →
      Contact.Row Q u v → Contact.Row Q a b) := by
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have prev := (repeat_stages s loop n).1
  constructor
  · intro u
    constructor
    · intro hu
      obtain ⟨_,_,a,r,eu,ua,ha⟩ := ((repeat_stages s loop (Nat.succ n)).1 u).mp hu
      obtain ⟨v,rev,match'⟩ := (repeat_branch loop w k' l' n ha).mpr (am_of (o:=o) r eu ua)
      exact ⟨a,v,(prev a).mpr ha,rev,match'⟩
    rintro ⟨a,v,ha,rev,match'⟩
    exact ⟨a,e,v,ha,(prev e).mpr (repeat_unit n),rev,match'⟩
  intro a b u v i j ha hb ui ai vj bj uv
  have ua := (repeat_branch loop w k' l' n ((prev a).mp ha)).mp ⟨i,ui,ai⟩
  have vb := (repeat_branch loop w k' l' n ((prev b).mp hb)).mp ⟨j,vj,bj⟩
  exact am_congr w ua vb uv uv

theorem repeat_all (s : rax_solution Q e K L) (loop : Q e e) (n : Nat)
    (hx : Contact.Stage K L n x) (hy : Contact.Stage K L n y) :
    ∃ p u v, K p e u ∧ K e p v ∧ Contact.Stage K L (Nat.succ n) u ∧
      Contact.Stage K L (Nat.succ n) v ∧ hs_match K L x y u v := by
  have prev := (repeat_stages s loop n).1
  have step := (repeat_stages s loop (Nat.succ n)).1
  obtain ⟨p,u,v,pe,ep,hu,hv,hit⟩ := repeat_cover s loop n ((prev x).mp hx) ((prev y).mp hy)
  exact ⟨p,u,v,pe,ep,(step u).mpr hu,(step v).mpr hv,hit⟩

#print axioms repeat_partition
#print axioms repeat_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
