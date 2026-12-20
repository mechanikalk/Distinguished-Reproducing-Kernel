import AbcTurnUniform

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

variable {A B C D' N R L J K T U : X}

theorem abc_lift_unique (w : rw_marked Q e o f M D P)
    (left : AbcRightLift Q e o d a b c n r i j k m s)
    (right : AbcRightLift Q e o D' A B C N R L J K T U)
    (de : SameRow Q d D') (aA : SameRow Q a A) (bB : SameRow Q b B) (cC : SameRow Q c C) :
    SameRow Q i L ∧ SameRow Q j J ∧ SameRow Q k K ∧ SameRow Q m T ∧ SameRow Q s U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,al,bl,ac,dt,_,_,_,⟨_,_,_,xx,yy,_⟩,point,_⟩ := left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,al',bl',ac',dt',_,_,_,⟨_,_,_,xx',yy',_⟩,point',_⟩ := right
  have ll := (an_group w).single ((ag_rows w aA cC am_refl).mp al) al'
  have x := am_congr w bl bl' bB ll
  have y := am_congr w dt dt' de (am_congr w ac ac' aA cC)
  have iL := am_congr w xx xx' x x
  have jJ := am_congr w yy yy' y y
  exact ⟨iL,jJ,abc_point_unique w point point' iL jJ⟩

/-- The two orders are tested explicitly. If both summands are odd,
    either order works. Uniqueness concerns the specified order. -/
def AbcRightLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (AbcUniform Q e o ↔ AbcRightBound Q e o) ∧
  (∃ I, Turn Q e o I) ∧
  (∀ a b c n r d, AbcPoint Q e o a b c n r → IntrinsicSum Q e e d →
    ((¬ CountDvd Q e o d b) ∨ (¬ CountDvd Q e o d a)) ∧
    ((¬ CountDvd Q e o d b) → ∃ i j k m s, AbcRightLift Q e o d a b c n r i j k m s) ∧
    ∃ i j k m s, AbcRightLift Q e o d a b c n r i j k m s ∨
      AbcRightLift Q e o d b a c n r i j k m s) ∧
  (∀ d a b c n r i j k m s D' A B C N R L J K T U,
    AbcRightLift Q e o d a b c n r i j k m s → AbcRightLift Q e o D' A B C N R L J K T U →
    SameRow Q d D' → SameRow Q a A → SameRow Q b B → SameRow Q c C →
    SameRow Q i L ∧ SameRow Q j J ∧ SameRow Q k K ∧ SameRow Q m T ∧ SameRow Q s U) ∧
  ∀ I, Turn Q e o I →
    (AbcUniform Q e o ↔ AbcTurnBound Q e o I) ∧
    (∀ d a b c n r i j k m s, AbcRightLift Q e o d a b c n r i j k m s →
      ∃ G H x y z g, AbcSquareView Q e o I G H x y ∧ AbcTurnReading Q e o G H x y z k g s) ∧
    ∀ G H x y, AbcSquareView Q e o I G H x y →
      ∃ z k g r i j m, AbcTurnReading Q e o G H x y z k g r ∧
        AbcLegs Q e o i j k x y z ∧ AbcPoint Q e o i j k m r ∧
        ∀ A B C R, AbcTurnReading Q e o G H x y A B C R →
          SameRow Q z A ∧ SameRow Q k B ∧ SameRow Q g C ∧ SameRow Q r R

theorem abc_right_laws (w : rw_marked Q e o f M D P) : AbcRightLaws Q e o := by
  refine ⟨abc_right_equiv w,turn_exists w,?_,?_,?_⟩
  · intro a b c n r d point two
    have one := abc_one_odd w point two
    refine ⟨one,abc_right_lift w point two,?_⟩
    rcases one with odd|odd
    · obtain ⟨i,j,k,m,s,lift⟩ := abc_right_lift w point two odd
      exact ⟨i,j,k,m,s,.inl lift⟩
    obtain ⟨i,j,k,m,s,lift⟩ := abc_right_lift w (abc_point_swap w point) two odd
    exact ⟨i,j,k,m,s,.inr lift⟩
  · intro d a b c n r i j k m s D' A B C N R L J K T U
    exact abc_lift_unique w
  intro I turn
  refine ⟨abc_turn_equiv w turn,?_,?_⟩
  · intro d a b c n r i j k m s
    exact abc_lift_view w turn
  intro G H x y view
  obtain ⟨z,k,g,r,i,j,m,read,legs,point⟩ := abc_turn_measure w turn view
  exact ⟨z,k,g,r,i,j,m,read,legs,point,fun _ _ _ _ => abc_turn_unique w read⟩

#print axioms abc_lift_unique
#print axioms AbcRightLaws
#print axioms abc_right_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
