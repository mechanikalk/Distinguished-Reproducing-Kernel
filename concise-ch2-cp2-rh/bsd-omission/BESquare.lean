import BESquareEq
import BESquareStride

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Read the opposite displacement on the output of a filter. The
    resulting comparison on the original readings has spacing p². -/
theorem be_square (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F G)
    (pp : am_mul Q e o p p m) (aa : am_mul Q e o a a s)
    (add : IntrinsicSum Q p p r) (sum : IntrinsicSum Q r c s)
    (au : IntrinsicSum Q a u o) :
    ∃ H, BOData Q e o H ∧ BEFilter Q e o p u G H ∧ BEFilter Q e o m c F H := by
  obtain ⟨H,hH,rev⟩ := be_square_supply w out hp np (whole_neg w ha au)
  refine ⟨H,hH,rev,?_⟩
  intro n x i j k hn nn nx ni nj nk
  have one := bk_stride w data hp np
  have two := bk_stride w one hp np
  have three := bk_stride w two hp np
  have four := bk_stride w three hp np
  have left := bk_stride w out hp np
  have right := bk_stride w left hp np
  have mid := be_square_lift w data out hp np (ad_axis w aa) rel
  have last := be_square_lift w one left hp np (ad_axis w aa) mid
  obtain ⟨y,ny⟩ := one.1 n hn nn
  obtain ⟨z,nz⟩ := two.1 n hn nn
  obtain ⟨v,nv⟩ := three.1 n hn nn
  obtain ⟨t,nt⟩ := four.1 n hn nn
  obtain ⟨A,nA⟩ := out.1 n hn nn
  obtain ⟨B,nB⟩ := left.1 n hn nn
  obtain ⟨E,nE⟩ := right.1 n hn nn
  have eq := be_square_eq w pp aa add sum au
    (rel n x y z A hn nn nx ny nz nA) (mid n y z v B hn nn ny nz nv nB)
    (last n z v t E hn nn nz nv nt nE) (rev n A B E k hn nn nA nB nE nk)
  have hm := count_mul w hp hp pp
  have nm := aq_live w pp np np
  have first := bk_stride w data hm nm
  have second := bk_stride w first hm nm
  have atZ : BKStride Q e o F m n z :=
    be_square_pair w hp np pp (fun _ _ h => h) nz
  have atT : BKStride Q e o (BKStride Q e o F m) m n t :=
    be_square_pair (F:=BKStride Q e o (BKStride Q e o F p) p) w hp np pp
      (fun _ _ h => be_square_pair w hp np pp (fun _ _ g => g) h) nt
  exact be_square_rows w eq am_refl (first.2.2 n n z i hn nn am_refl atZ ni)
    (second.2.2 n n t j hn nn am_refl atT nj) am_refl

#print axioms be_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
