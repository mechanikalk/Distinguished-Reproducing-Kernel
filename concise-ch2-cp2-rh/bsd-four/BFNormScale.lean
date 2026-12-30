import BFNormClear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- Products of rational square readings are rational squares. -/
theorem bf_norm_mul (w : rw_marked Q e o f M D P)
    (sx : BPSquare Q e o x) (sy : BPSquare Q e o y)
    (xy : am_mul Q e o x y z) : BPSquare Q e o z := by
  obtain ⟨a,ra,aa⟩ := sx
  obtain ⟨b,rb,bb⟩ := sy
  obtain ⟨c,ab,_⟩ := am_total w (zr_axis w ra) b
  exact ⟨c,zr_mul w ra rb ab,rr_square_product w aa bb ab xy⟩

/-- With r = cz and rt = cd, multiply the two readings by the
    rational square z. Then zt = d and zr = c times the square of z. -/
theorem bf_norm_scale (w : rw_marked Q e o f M D P)
    (nr : ¬ SameRow Q r o) (prod : am_mul Q e o r t k)
    (sq : BPSquare Q e o u) (sz : BPSquare Q e o z)
    (cz : am_mul Q e o c z r) (cd : am_mul Q e o c d k) :
    ∃ x y l, ZRational Q e o z ∧ am_mul Q e o z z x ∧
      BPSquare Q e o y ∧ am_mul Q e o z u y ∧ am_mul Q e o z t d ∧
      am_mul Q e o z r l ∧ am_mul Q e o c x l := by
  obtain ⟨a,ra,aa⟩ := id sz
  have rz := zr_mul w ra ra aa
  have az := zr_axis w rz
  have nc : ¬ SameRow Q c o := fun co => nr ((am_zero w cz).mpr (.inl co))
  obtain ⟨x,zz,_⟩ := am_total w az z
  obtain ⟨y,zu,_⟩ := am_total w az u
  obtain ⟨l,zr,_⟩ := am_total w az r
  obtain ⟨m,zt,_⟩ := am_total w az t
  obtain ⟨_,cm,_⟩ := am_total w (ad_axis w cz) m
  have md := (am_cancel w nc cm cd).mpr (am_rev (am_assoc w cz zt prod cm))
  exact ⟨x,y,l,rz,zz,bf_norm_mul w sz sq zu,zu,am_move w zt am_refl am_refl md,
    zr,raq_cross w zz cz zr⟩

/-- If b + d = a, the square of d plus two copies of ba is the
    sum of the squares of a and b. -/
theorem bf_norm_diff (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y)
    (bd : IntrinsicSum Q b d a) (dd : am_mul Q e o d d t)
    (ba : am_mul Q e o b a c) (cc : IntrinsicSum Q c c h)
    (xy : IntrinsicSum Q x y v) : IntrinsicSum Q t h v := by
  have grp := an_group w
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w dd) b
  obtain ⟨l,da,_⟩ := am_total w (ad_axis w dd) a
  have left := ag_distrib w bd bb (aq_comm w db (ad_axis w bb)) ba
  have right := ag_distrib w bd db dd da
  have outer := ad_right w grp bd ba da aa
  obtain ⟨_,ly⟩ := grp.reversible.toProbeSum.total l y
  have mid := az_rotate w (an_swap w right) (an_swap w left) ly
  exact az_rotate w mid cc (bp_swap w (an_swap w outer) xy ly)

#print axioms bf_norm_mul
#print axioms bf_norm_scale
#print axioms bf_norm_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
