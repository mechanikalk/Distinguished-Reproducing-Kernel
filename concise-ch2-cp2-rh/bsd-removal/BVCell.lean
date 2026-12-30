import BVUnique
import BVOutside
import BVReduce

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- The actual cell occupied by one rational pair in the original grid. -/
def BVCell (Q : X → X → Prop) (e o p x y t : X) : Prop :=
  ∃ a b, BQCell Q e o p t a b ∧ Smaller Q e o a p ∧ Smaller Q e o b p ∧
    BVAt Q e o p x a ∧ BVAt Q e o p y b

theorem bv_cell_same (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p m)
    (left : BVCell Q e o p x y t) (right : BVCell Q e o p x y s) : SameRow Q t s := by
  obtain ⟨a,b,⟨l,le,div⟩,ap,bp,xa,yb⟩ := left
  obtain ⟨c,d,⟨j,je,other⟩,cp,dp,xc,yd⟩ := right
  have ac := bv_unique w hp div.2.1 other.2.1 ap cp xa xc
  have bd := bv_unique w hp div.1 other.1 bp dp yb yd
  obtain ⟨_,_,_,_,_,single⟩ := (bq_grid w hp.1 hp.2.1 pp).2 a b div.2.1 div.1 ap bp
  exact am_trans (am_rev (single t a b am_refl am_refl ⟨l,le,div⟩))
    (single s c d ac bd ⟨j,je,other⟩)

theorem bv_at_move (w : rw_marked Q e o f M D P)
    (left : BVAt Q e o p x a) (xu : SameRow Q x u) (ab : SameRow Q a b) :
    BVAt Q e o p u b := by
  obtain ⟨z,az,blank⟩ := left
  exact ⟨z,(ag_rows w ab am_refl xu).mp az,blank⟩

theorem bv_cell_move (w : rw_marked Q e o f M D P)
    (left : BVCell Q e o p x y t) (xu : SameRow Q x u) (yv : SameRow Q y v)
    (ts : SameRow Q t s) : BVCell Q e o p u v s := by
  obtain ⟨a,b,⟨l,le,div⟩,ap,bp,xa,yb⟩ := left
  exact ⟨a,b,⟨l,(ag_rows w am_refl am_refl ts).mp le,div⟩,ap,bp,
    bv_at_move w xa xu am_refl,bv_at_move w yb yv am_refl⟩

/-- Only the abscissa needs to be separated. -/
theorem bv_apart (w : rw_marked Q e o f M D P)
    (hx : ZRational Q e o x) (hu : ZRational Q e o u) (ne : ¬ SameRow Q x u) :
    BVOutside Q e o (fun p => ∀ y v t, BVCell Q e o p x y t → BVCell Q e o p u v t → False) := by
  refine bv_map (bv_separate w hx hu ne) ?_
  rintro p hp sep y v t ⟨a,b,first,_,_,xa,_⟩ ⟨c,d,second,_,_,uc,_⟩
  exact sep c (bv_at_move w xa am_refl (bq_cell_unique w hp.1 first second am_refl).1) uc

#print axioms BVCell
#print axioms bv_cell_same
#print axioms bv_at_move
#print axioms bv_cell_move
#print axioms bv_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
