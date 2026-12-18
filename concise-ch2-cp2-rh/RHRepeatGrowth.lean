import RHRepeatUnique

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


/-- Include every first image whose next image belongs to S.
    No choice is made among the possible motions. -/
def FirstImages (Q : X → X → Prop) (e : X) (S : X → Prop) (x : X) :=
  ∃ H G a, sc_pair Q H G ∧ H e x ∧ H x a ∧ S a

/-- Start at the unit row. The natural number counts iterations only. -/
def UnitStage (Q : X → X → Prop) (e : X) (n : Nat) : X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (SameRow Q e)
    (fun _ S => FirstImages Q e S) n

theorem repeat_lift (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    {Y Z : X → Prop} (ea : Aligned Q e a) (live : ¬ Origin Q a)
    (yes : Z a) (fresh : ∀ b, Y b → ¬ SameRow Q a b) :
    ∃ x, Aligned Q e x ∧ ¬ Origin Q x ∧ FirstImages Q e Z x ∧
      ∀ y, FirstImages Q e Y y → ¬ SameRow Q x y := by
  obtain ⟨H,G,x,p,ex,xa⟩ := (repeat_roots sym loop run a ea).resolve_left live
  have nx : ¬ Origin Q x := fun z => live ((sc_origin p xa).mp z)
  refine ⟨x,(p.1.2.2 ex e).mp am_unit,nx,⟨H,G,a,p,ex,xa,yes⟩,?_⟩
  rintro y ⟨A,B,b,q,ey,yb,old⟩ xy
  exact fresh b old (repeat_unique sym off p q ex xa ey yb xy)

theorem repeat_keep (n : Nat) :
    ∀ x, UnitStage Q e n x → UnitStage Q e (Nat.succ n) x := by
  induction n with
  | zero =>
    intro x h
    obtain ⟨U,p,sat⟩ := ge_saturate (sc_refl Q)
    exact ⟨U,_,x,p,sat _ _ _ rfl h,sat _ _ _ rfl am_refl,h⟩
  | succ n step =>
    rintro x ⟨H,G,a,p,ex,xa,old⟩
    exact ⟨H,G,a,p,ex,xa,step a old⟩

/-- Strict increase at every depth follows from a single genuine
    interchange. No growth hypothesis, enumeration or field. -/
theorem repeat_growth (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (start : ∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e)
    (n : Nat) :
    (∀ x, UnitStage Q e n x → UnitStage Q e (Nat.succ n) x) ∧
    ∃ x, Aligned Q e x ∧ ¬ Origin Q x ∧ UnitStage Q e (Nat.succ n) x ∧
      ∀ y, UnitStage Q e n y → ¬ SameRow Q x y := by
  refine ⟨repeat_keep n,?_⟩
  induction n with
  | zero =>
    obtain ⟨x,H,G,ne,p,ex,xe⟩ := start
    have nx : ¬ Origin Q x := fun z => (sc_origin p xe).mp z e loop
    exact ⟨x,(p.1.2.2 ex e).mp am_unit,nx,⟨H,G,e,p,ex,xe,am_refl⟩,
      fun _ old row => ne (am_trans old (am_rev row))⟩
  | succ n step =>
    obtain ⟨a,ea,live,yes,fresh⟩ := step
    exact repeat_lift sym loop off run ea live yes fresh

#print axioms FirstImages
#print axioms UnitStage
#print axioms repeat_lift
#print axioms repeat_keep
#print axioms repeat_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
