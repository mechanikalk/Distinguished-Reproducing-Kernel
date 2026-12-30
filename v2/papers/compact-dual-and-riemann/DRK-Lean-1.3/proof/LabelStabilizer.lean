import LabelShift

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- Rotating the shifted variable by a cube root of unity permutes the
two allowed compact fibres, including the conjugate alternative. -/
theorem label_rotate (w : rw_marked Q e o f M D P) {k x y r u v : X}
    (wx : LabelCoefficients Q e o k x)
    (rr : hs_cube Q e o r e) (ex : IntrinsicSum Q e x u)
    (ey : IntrinsicSum Q e y v) (mul : am_mul Q e o r u v) :
    LabelCoefficients Q e o k y := by
  have ru := an_sum_axis w am_unit wx.1 ex
  have ry := az_diff_axis w am_unit (am_closed w mul ru) ey
  have push : ∀ {a b p q z}, hs_cube Q e o z e → ac_shift Q e o a k →
      IntrinsicSum Q e a p → IntrinsicSum Q e b q → am_mul Q e o z p q →
      ac_shift Q e o b k := by
    rintro a b p q z cz ⟨l,j,el,ll,lj⟩ ep eq zp
    have lq := am_move w zp am_refl ((an_group w).single ep el) am_refl
    obtain ⟨m,qq,qm⟩ := hs_cube_product w cz (show hs_cube Q e o l k from ⟨j,ll,lj⟩) lq am_one_left
    exact ⟨q,m,eq,qq,qm⟩
  refine ⟨ry,?_⟩
  rcases wx.2 with h|⟨a,xa,h⟩
  · exact .inl (push rr h ex ey mul)
  obtain ⟨s,rs,star,_⟩ := am_star_total w (cube_input w rr).1
  obtain ⟨l,sl,_⟩ := denominator_cube w rs
  have le := am_star_congr w (cube_adjoint w star rr sl) am_star_one am_refl
  obtain ⟨j,ss,sj⟩ := sl
  have se : hs_cube Q e o s e := ⟨j,ss,am_move w sj am_refl am_refl le⟩
  obtain ⟨b,_,yb,_⟩ := am_star_total w ry
  obtain ⟨p,ep⟩ := (an_group w).reversible.toProbeSum.total e a
  obtain ⟨q,eq⟩ := (an_group w).reversible.toProbeSum.total e b
  obtain ⟨t,sp,_⟩ := am_total w rs p
  have vt := ac_star_product w star (ap_star_add w am_star_one xa ex ep) mul sp
  have tq := am_star_congr w vt (ap_star_add w am_star_one yb ey eq) am_refl
  exact .inr ⟨b,yb,push se h ep eq (am_move w sp am_refl am_refl tq)⟩

/-- The two orders of applying a dilation and a rotation about −1
differ by translation. A finite nonempty fibre admits no such translation.
This proves the stabilizer statement without dividing by its cardinality. -/
theorem label_stabilizer (w : rw_marked Q e o f M D P) {k a d : X}
    (wa : LabelCoefficients Q e o k a) (rd : Aligned Q e d)
    (nd : ¬ SameRow Q d o)
    (acts : ∀ x y, Aligned Q e x → am_mul Q e o d x y →
      (LabelCoefficients Q e o k x ↔ LabelCoefficients Q e o k y)) :
    SameRow Q d e := by
  have g := an_group w
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,en⟩ := g.reversible.onto e o
  obtain ⟨r,ur⟩ := g.reversible.onto u o
  have nn := sign_unit w en
  have nc : hs_cube Q e o n n := ⟨e,nn,am_one_right w (an_axis w en).1⟩
  have cr := hs_cube_product w nc (sixth_cube w pair en) (sign_mul w en ur) nn
  have rr := (cube_input w cr).1
  obtain ⟨t,et⟩ := g.reversible.onto e r
  have rt := az_diff_axis w am_unit rr et
  have nt : ¬ SameRow Q t o := by
    intro to'
    have er := (rc_add_zero w to').mp et
    exact (sixth_not_unit w pair).2 ((ag_rows w (am_rev er) am_refl am_refl).mp (an_swap w ur))
  obtain ⟨j,dj,_⟩ := am_total w rd t
  obtain ⟨c,tc⟩ := g.reversible.onto t j
  have rc := az_diff_axis w rt (am_closed w dj rt) tc
  suffices co : SameRow Q c o from
    (am_cancel w nt (aq_comm w dj rt) (am_one_right w rt)).mpr
      (am_rev ((rc_add_zero w co).mp tc))
  apply label_translation w wa rc
  intro x wx
  -- Invert the affine rotation to obtain m with r*m+t=x.
  have cr' := cr
  obtain ⟨s,rs,se⟩ := cr'
  have cs := hs_cube_product w cr cr rs am_one_left
  obtain ⟨q,ex⟩ := g.reversible.toProbeSum.total e x
  obtain ⟨l,sl,_⟩ := am_total w (cube_input w cs).1 q
  obtain ⟨m,em⟩ := g.reversible.onto e l
  have wm := label_rotate w wx cs ex em sl
  obtain ⟨z,rz,_⟩ := am_total w rr l
  have zq := am_rev (am_assoc w se sl am_one_left rz)
  obtain ⟨h,rh,_⟩ := am_total w rr m
  have rqh := ag_distrib w em (am_one_right w rr) rh (am_move w rz am_refl am_refl zq)
  obtain ⟨x',th⟩ := g.reversible.toProbeSum.total t h
  have ht := an_swap w ((ag_rows w am_refl am_refl
    (g.cancel (az_rotate w et th rqh) ex am_refl)).mp th)
  obtain ⟨b,bd⟩ := ap_divide w rd wm.1 nd
  have db := aq_comm w bd rd
  have wb := (acts b m (ad_axis w bd) db).mpr wm
  -- Apply the rotation first and the dilation second.
  obtain ⟨p,rp,_⟩ := am_total w rr b
  obtain ⟨y,py⟩ := g.reversible.toProbeSum.total p t
  obtain ⟨i,eb⟩ := g.reversible.toProbeSum.total e b
  obtain ⟨a',ra,_⟩ := am_total w rr i
  have rpa := ag_distrib w eb (am_one_right w rr) rp ra
  have ey := az_rotate w et (an_swap w py) rpa
  have wy := label_rotate w wb cr eb ey ra
  obtain ⟨b',dy,_⟩ := am_total w rd y
  have wy' := (acts _ _ wy.1 dy).mp wy
  obtain ⟨s',dr,_⟩ := am_total w rd r
  obtain ⟨h',sb,_⟩ := am_total w (am_closed w dr rr) b
  obtain ⟨l',dp,_⟩ := am_total w rd p
  have lh := am_trans (am_rev (am_assoc w dr rp sb dp))
    (am_assoc w (aq_comm w dr rr) db sb rh)
  have hj := ag_distrib w py (am_move w dp am_refl am_refl lh) dj dy
  exact ⟨b',thermal_regroup w ht tc hj,wy'⟩

#print axioms label_stabilizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
