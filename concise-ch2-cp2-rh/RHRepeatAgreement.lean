import RHRepeatNext
import RHMotion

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


variable {Y Z : X → Prop}

theorem repeat_next_move (eq : ∀ x, Y x ↔ Z x) :
    Contact.Next K L Y u ↔ Contact.Next K L Z u :=
  exists_congr fun x => exists_congr fun y => exists_congr fun _ =>
    and_congr (eq x) (and_congr (eq y) Iff.rfl)

theorem repeat_next_flip :
    Contact.Next K L Y u ↔ Contact.Next L K Y u := by
  constructor
  · rintro ⟨x,y,v,hx,hy,⟨p,q,h⟩,k,l⟩
    exact ⟨x,y,v,hx,hy,⟨p,q,h.symm⟩,l,k⟩
  rintro ⟨x,y,v,hx,hy,⟨p,q,h⟩,l,k⟩
  exact ⟨x,y,v,hx,hy,⟨p,q,h.symm⟩,k,l⟩

/-- The table-only iteration agrees with the motion iteration at
    every depth. Either face can provide the starting labels. -/
theorem repeat_stages (s : rax_solution Q e K L) (loop : Q e e) (n : Nat) :
    (∀ x, Contact.Stage K L n x ↔ UnitStage Q e n x) ∧
    (∀ x, Contact.Stage L K n x ↔ UnitStage Q e n x) := by
  induction n with
  | zero => exact ⟨fun _ => (hs_common_unit s).1,fun _ => (hs_common_unit s).2⟩
  | succ n step =>
    exact ⟨fun _ => (repeat_next_move step.1).trans (repeat_next s loop n),
      fun _ => repeat_next_flip.trans ((repeat_next_move step.2).trans (repeat_next s loop n))⟩

/-- The interchange used to start strict growth comes from the
    recovered additive inverse of the unit. -/
theorem repeat_start (w : rw_marked Q e o f M D P) :
    ∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e := by
  obtain ⟨x,ex,_⟩ := (an_group w).inverse e
  obtain ⟨ne,H,G,p,a,b⟩ := (interchange_iff w).mpr ex
  exact ⟨x,H,G,ne,am_exact w p,a,b⟩

theorem repeat_outside (w : rw_marked Q e o f M D P) (loop : Q e e) :
    ¬ ∀ y, Contact.A Q e y := by
  have nf : ¬ Origin Q f := fun z => (w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp z e loop
  exact fun all => ge_off w.1 nf w.2.2.2.1 (fun y => frame_direction.mp (all y))

/-- The statement quantifies over actual table labels, including
    every name of the same row. A fresh label differs on the contacts. -/
theorem repeat_strict (s : rax_solution Q e K L) (loop : Q e e) (n : Nat) :
    (∀ x, Contact.Stage K L n x → Contact.Stage K L (Nat.succ n) x) ∧
    ∃ x, Contact.Stage K L (Nat.succ n) x ∧
      (∀ y, Contact.Stage K L n y → ¬ Contact.Row Q x y) ∧
      ∃ p q, K p e x ∧ L q e x := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have run := ((repeat_support loop).mp ⟨K,L,s⟩).1
  obtain ⟨keep,x,_,_,new,fresh⟩ :=
    repeat_growth w.1 loop (repeat_outside w loop) run (repeat_start w) n
  have old := (repeat_stages s loop n).1
  have next := (repeat_stages s loop (Nat.succ n)).1
  exact ⟨fun y h => (next y).mpr (keep y ((old y).mp h)),x,(next x).mpr new,
    fun y h => fresh y ((old y).mp h),repeat_outputs s loop _ new⟩

#print axioms repeat_next_move
#print axioms repeat_next_flip
#print axioms repeat_stages
#print axioms repeat_start
#print axioms repeat_outside
#print axioms repeat_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
