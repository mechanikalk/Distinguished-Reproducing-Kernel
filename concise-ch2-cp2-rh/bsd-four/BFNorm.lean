import BFNormTwo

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

/-- In the anchor test, r = 2z would give
    uz + z² = 3((z − 1)² + 1), with z itself a rational square. -/
theorem bf_norm_first (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (nr : ¬ SameRow Q r o) (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u)
    (add : IntrinsicSum Q r t v) (gap : IntrinsicSum Q u h v)
    (bad : BFBy Q e o n r) : False := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have aq := ad_axis w qn
  obtain ⟨z,sz,nz⟩ := bad
  obtain ⟨x,y,l,rz,zz,sy,zu,zt,zr,nx⟩ :=
    bf_norm_scale w nr prod sq sz nz (raq_cross w qn nn qj)
  obtain ⟨_,qr,_⟩ := am_total w aq r
  obtain ⟨_,zv,_⟩ := am_total w (zr_axis w rz) v
  have lh := ag_distrib w add zr zt zv
  have yz := ag_distrib w gap zu (aq_comm w (am_compose w qn nz qr) (zr_axis w rz)) zv
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨d,ed⟩ := grp.reversible.onto e z
  have rd := zr_sub w rz one ed
  obtain ⟨a,dd,_⟩ := am_total w (zr_axis w rd) d
  obtain ⟨_,xe⟩ := plus x e
  have ar := bf_norm_diff w zz am_one_left ed dd am_one_left ((ri_double w two).mp nz) xe
  obtain ⟨A,ae⟩ := plus a e
  obtain ⟨B,xn⟩ := plus x n
  have row := bp_swap w ar (defect_assoc w xe two xn) ae
  obtain ⟨_,qx,_⟩ := am_total w aq x
  obtain ⟨_,qA,_⟩ := am_total w aq A
  obtain ⟨_,qB,_⟩ := am_total w aq B
  have left := ag_distrib w row qA qr qB
  have lx := ad_right w grp (an_swap w en) nx am_one_left qx
  have vx := bp_swap w lx (ag_distrib w xn qx qn qB) lh
  obtain ⟨_,yx⟩ := plus y x
  have eq := grp.cancel (an_swap w left) (an_swap w (bp_swap w yz vx yx)) am_refl
  have live := (ro_rise w (rr_norm w (zr_real w rd) dd) (ro_unit w) ae).2
  exact bf_norm_descent w two en ⟨d,rd,dd⟩ ⟨e,one,am_one_left⟩ ae sy ⟨z,rz,zz⟩ yx live
    (am_move w qA am_refl am_refl eq)

/-- In the return test, the factor two is excluded by the shifted
    squares. The factor three would give uz + 4 = 3(z² + 4z). -/
theorem bf_norm_second (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (nr : ¬ SameRow Q r o) (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u)
    (add : IntrinsicSum Q r k v) (gap : IntrinsicSum Q u t v)
    (bad : BFBy Q e o n r ∨ BFBy Q e o q r) : False := by
  rcases bad with first|⟨z,sz,qz⟩
  · exact bf_norm_two w two en nn qn qj nr prod sq add gap first
  obtain ⟨x,y,l,rz,zz,sy,zu,zt,zr,qx⟩ := bf_norm_scale w nr prod sq sz qz qj
  have az := zr_axis w rz
  have rn := zr_whole w (.inl (rc_succ (count_one w) two))
  have sj : BPSquare Q e o j := ⟨n,rn,nn⟩
  obtain ⟨b,jz,_⟩ := am_total w (am_closed w nn (ad_axis w nn)) z
  have sb := bf_norm_mul w sj sz jz
  obtain ⟨_,qb,_⟩ := am_total w (ad_axis w qj) b
  obtain ⟨_,zv,_⟩ := am_total w az v
  have row := ag_distrib w add zr (aq_comm w (am_compose w qj jz qb) az) zv
  have yj := ag_distrib w gap zu zt zv
  obtain ⟨A,xb⟩ := (an_group w).reversible.toProbeSum.total x b
  obtain ⟨_,qA,_⟩ := am_total w (ad_axis w qj) A
  have eq := (an_group w).single (ag_distrib w xb qx qb qA) row
  have live : ¬ SameRow Q z o := fun zo => nr ((am_zero w qz).mpr (.inr zo))
  obtain ⟨d,rd,dd⟩ := id sb
  have pos := ro_rise w (rr_norm w (zr_real w rd) dd)
    ⟨rr_norm w (zr_real w rz) zz,aq_live w zz live live⟩ (an_swap w xb)
  exact bf_norm_descent w two en ⟨z,rz,zz⟩ sb xb sy sj yj pos.2
    (am_move w qA am_refl am_refl eq)

#print axioms bf_norm_first
#print axioms bf_norm_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
