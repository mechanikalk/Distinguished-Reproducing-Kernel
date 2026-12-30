import BCvTwo
import BCvThird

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Opposite columns have sum zero in the original prime test. -/
def BCvFlip (Q : X → X → Prop) (e o p x y : X) : Prop :=
  ∃ a, IntrinsicSum Q x y a ∧ BVNull Q e o p a

theorem bcv_flip (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) :
    ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BCvFlip Q e o p x y := by
  obtain ⟨y,a,hy,yp,xy,na⟩ := bcv_complement w hp hx
  exact ⟨y,hy,yp,a,xy,na⟩

theorem bcv_flip_swap (w : rw_marked Q e o f M D P)
    (xy : BCvFlip Q e o p x y) : BCvFlip Q e o p y x := by
  obtain ⟨a,add,na⟩ := xy
  exact ⟨a,an_swap w add,na⟩

theorem bcv_flip_move (w : rw_marked Q e o f M D P)
    (xy : BCvFlip Q e o p x y) (xu : SameRow Q x u) (yv : SameRow Q y v) :
    BCvFlip Q e o p u v := by
  obtain ⟨a,add,na⟩ := xy
  exact ⟨a,(ag_rows w xu yv am_refl).mp add,na⟩

theorem bcv_flip_unique (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (xy : BCvFlip Q e o p x y) (xz : BCvFlip Q e o p x z) : SameRow Q y z := by
  obtain ⟨_,ya,na⟩ := xy
  obtain ⟨_,zb,nb⟩ := xz
  obtain ⟨d,yd⟩ := (an_group w).reversible.onto y z
  have nd := bv_null_diff w hp na nb (bp_sum w ya zb yd)
  exact bv_unique w hp hy hz yp zp ⟨d,yd,nd⟩ (bv_equal w hp am_refl)

#print axioms BCvFlip
#print axioms bcv_flip
#print axioms bcv_flip_swap
#print axioms bcv_flip_move
#print axioms bcv_flip_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
