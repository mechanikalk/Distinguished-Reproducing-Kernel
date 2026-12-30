import QuatDivision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- Reading the four fixed coefficients of the action at f. -/
def QuatFour (Q : X → X → Prop) (e o f i a b c d y : X) : Prop :=
  ∃ u v, QuatPair Q e o i a b u ∧ QuatPair Q e o i c d v ∧ QuatAct Q e o f u v f y

theorem quat_pair_congr (w : rw_marked Q e o f M D P)
    (p : QuatPair Q e o i a b u) (q : QuatPair Q e o i g h v)
    (ag : SameRow Q a g) (bh : SameRow Q b h) : SameRow Q u v := by
  obtain ⟨_,_,_,ib,as'⟩ := p
  obtain ⟨_,_,_,ih,gt⟩ := q
  exact (an_group w).single ((ag_rows w ag (am_congr w ib ih am_refl bh) am_refl).mp as') gt

def QuatFourLaws (Q : X → X → Prop) (e o f i : X) : Prop :=
  (∀ y, ∃ a b c d, QuatFour Q e o f i a b c d y) ∧
  (∀ a b c d, am_star Q e o a a → am_star Q e o b b → am_star Q e o c c →
    am_star Q e o d d → ∃ y, QuatFour Q e o f i a b c d y) ∧
  ∀ a b c d g h j l x y, QuatFour Q e o f i a b c d x → QuatFour Q e o f i g h j l y →
    (SameRow Q x y ↔ SameRow Q a g ∧ SameRow Q b h ∧ SameRow Q c j ∧ SameRow Q d l)

theorem quat_four_laws (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    QuatFourLaws Q e o f i := by
  refine ⟨?_,?_,?_⟩
  · intro y
    obtain ⟨u,v,ru,rv,fy⟩ := quat_realize w y
    obtain ⟨a,b,ab⟩ := quat_pair_total w hi ru
    obtain ⟨c,d,cd⟩ := quat_pair_total w hi rv
    exact ⟨a,b,c,d,u,v,ab,cd,fy⟩
  · intro a b c d sa sb sc sd
    obtain ⟨u,ab⟩ := quat_pair_make w hi sa sb
    obtain ⟨v,cd⟩ := quat_pair_make w hi sc sd
    obtain ⟨y,fy⟩ := quat_act_total w (quat_pair_axis w ab) (quat_pair_axis w cd) f
    exact ⟨y,u,v,ab,cd,fy⟩
  rintro a b c d g h j l x y ⟨_,_,ab,cd,fx⟩ ⟨_,_,gh,jl,fy⟩
  constructor
  · intro xy
    obtain ⟨up,vq⟩ := quat_faithful w fx fy xy
    obtain ⟨ag,bh⟩ := quat_pair_unique w hi ab gh up
    exact ⟨ag,bh,quat_pair_unique w hi cd jl vq⟩
  rintro ⟨ag,bh,cj,dl⟩
  exact quat_act_congr w fx fy (quat_pair_congr w ab gh ag bh) (quat_pair_congr w cd jl cj dl) am_refl

#print axioms QuatFour
#print axioms quat_pair_congr
#print axioms QuatFourLaws
#print axioms quat_four_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
