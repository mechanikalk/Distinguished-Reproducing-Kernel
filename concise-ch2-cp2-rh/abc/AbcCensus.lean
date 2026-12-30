import AbcLabel
import AbcPigeon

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

variable {B H R W F : X}

/-- A count bound independent of coding. Any listing indexed by the
    rows below n, with no shared triple across distinct rows, has n ≤ W.
    An index may have several witnesses. -/
def AbcAtMost (Q : X → X → Prop) (e o W : X) (S : X → X → X → Prop) : Prop :=
  ∀ (n : X) (T : X → X → X → X → Prop), rc_count Q e o n →
    (∀ x, rc_count Q e o x → Smaller Q e o x n → ∃ a b c, T x a b c ∧ S a b c) →
    (∀ x y a b c i j k, T x a b c → T y i j k →
      SameRow Q a i → SameRow Q b j → SameRow Q c k → SameRow Q x y) →
    Within Q e o n W

theorem abc_fewer {S T : X → X → X → Prop} (bound : AbcAtMost Q e o W T)
    (part : ∀ a b c, S a b c → T a b c) : AbcAtMost Q e o W S := by
  intro n A hn all sep
  refine bound n A hn ?_ sep
  intro x hx xn
  obtain ⟨a,b,c,ax,hit⟩ := all x hx xn
  exact ⟨a,b,c,ax,part a b c hit⟩

/-- Decode the same output on two readings before applying the
    finite comparison. Neither grouping nor code has to be unique. -/
theorem abc_label_count (w : rw_marked Q e o f M D P) {S : X → X → X → Prop}
    (hB : rc_count Q e o B) (two : IntrinsicSum Q e e F) (hW : rc_count Q e o W)
    (cover : ∀ a b c, S a b c → ∃ j, rc_count Q e o j ∧ Smaller Q e o j W ∧
      AbcLabel Q e o B l F a b c j) : AbcAtMost Q e o W S := by
  intro n T hn all sep
  refine abc_pigeon w (R := fun x j => ∃ a b c, T x a b c ∧ AbcLabel Q e o B l F a b c j)
    hn hW ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,c,ax,hit⟩ := all x hx xn
    obtain ⟨j,hj,jW,label⟩ := cover a b c hit
    exact ⟨j,hj,jW,a,b,c,ax,label⟩
  rintro x y i j ⟨a,b,c,ax,left⟩ ⟨A,C,E,ay,right⟩ ij
  obtain ⟨aa,bb,cc⟩ := abc_label_decode w hB two left right ij
  exact sep x y a b c A C E ax ay aa bb cc

#print axioms AbcAtMost
#print axioms abc_fewer
#print axioms abc_label_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
