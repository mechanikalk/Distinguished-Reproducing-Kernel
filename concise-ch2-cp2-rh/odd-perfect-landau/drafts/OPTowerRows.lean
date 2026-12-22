import OPTowerPeak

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


/-- If the predecessor of r has at most m prime rows, an odd
    divisor C of z with divisor reading a power of r has at most
    2+8m prime rows. An extra row would give a length dividing
    the predecessor while missing that same row. -/
theorem op_tower_rows {A Y E C L I V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (dl : am_mul Q e o d l E) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h p)
    (pe : IntrinsicSum Q p e Y) (zz : IntrinsicSum Q z z Y)
    (hz : rc_count Q e o z) (cz : CountDvd Q e o C z) (oc : ¬ CountDvd Q e o d C)
    (rv : rpow_at Q e o r v a) (read : DivisorRead Q e o C c a)
    (le : IntrinsicSum Q L e r) (few : OPFew Q e o L m)
    (me : am_mul Q e o m E I) (sum : IntrinsicSum Q d I V) :
    OPFew Q e o C V := by
  have one := count_one w
  have hd := rc_succ one two
  have hE := count_mul w hd (rc_succ (rc_succ hd three) four) dl
  have hV := count_add w hd (count_mul w few.1 hE me) sum
  obtain ⟨H,ve⟩ := (an_group w).reversible.toProbeSum.total V e
  rcases op_tail_cases w read hV ve with bound|⟨S,W,prod,all⟩
  · exact bound
  have high : Smaller Q e o V H := ⟨e,one,am_one_live w,ve⟩
  have many : ¬ OPFew Q e o C V := fun small => read_no_back w high (small.2 S H W prod all)
  have rows := op_focus_rows w two hr odd rv read oc hV ve many
  obtain ⟨b,hb,be⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have hL := count_move w hb (rc_injective w be le am_refl)
  have nL : ¬ SameRow Q L o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨B,q,j,y,i,u,s,x,_,re,_,_,_,_,_,_,_,_,_,_,_,sb,miss⟩ :=
    op_tower_avoid w two three four dl hr odd hg eg dg pow first pe zz one (am_one_live w)
      hz am_one_left cz oc rows ⟨e,one,am_one_live w,two⟩ hd me sum high hL nL few
  exact (miss (cd_move w sb am_refl (rc_injective w re le am_refl))).elim

#print axioms op_tower_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
