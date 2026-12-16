import SignedPole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three successive differences on a closed cycle add to zero. -/
theorem hp_cycle (w : rw_marked Q e o f M D P)
    (qi : IntrinsicSum Q q i p) (pj : IntrinsicSum Q p j r)
    (rk : IntrinsicSum Q r k q) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have g := an_group w
  have pt := az_rotate w pj jk rk
  obtain ⟨z,iz⟩ := g.reversible.toProbeSum.total i t
  have qz := az_rotate w qi iz pt
  have zo := g.cancel qz (g.reversible.toProbeSum.zero g.origin q).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp iz

/-- Multiply the minors by the coordinates of the first input.
    The adjacent cubic terms agree by commutation of the scalar actions. -/
theorem hp_first_dot (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  obtain ⟨⟨p,q,bz,cy,s₀⟩,⟨r,s,cx,az,s₁⟩,u,v,ay,bx,s₂⟩ := h
  obtain ⟨p',ap,_⟩ := am_total w (ad_axis w ai) p
  obtain ⟨q',aq,_⟩ := am_total w (ad_axis w ai) q
  obtain ⟨r',br,_⟩ := am_total w (ad_axis w bj) r
  obtain ⟨s',bs,_⟩ := am_total w (ad_axis w bj) s
  obtain ⟨u',cu,_⟩ := am_total w (ad_axis w ck) u
  obtain ⟨v',cv,_⟩ := am_total w (ad_axis w ck) v
  have ps := az_actions w (ap_star_add w) bz ap az bs
  have rv := az_actions w (ap_star_add w) cx br bx cv
  have uq := az_actions w (ap_star_add w) ay cu cy aq
  exact hp_cycle w (ag_distrib w s₀ aq ai ap)
    (ag_distrib w s₁ (am_move w bs am_refl am_refl (am_rev ps)) bj br)
    (ag_distrib w s₂ (am_move w cv am_refl am_refl (am_rev rv)) ck
      (am_move w cu am_refl am_refl uq)) jk

theorem hp_reflect_minor (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : hp_minor Q e o y x b a r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,aq_comm w ay ry,aq_comm w bx rx,sum⟩

/-- Exchanging the two inputs and the final two axes preserves the
    orientation. Thus the first dot calculation also gives the second. -/
theorem hp_second_dot (w : rw_marked Q e o f M D P)
    (axes : hp_axes Q e B) (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o B.1 C.1 i) (bj : am_mul Q e o B.2.1 C.2.1 j)
    (ck : am_mul Q e o B.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have flip : hp_wedge Q e o (B.1,B.2.2,B.2.1) (A.1,A.2.2,A.2.1) (C.1,C.2.2,C.2.1) :=
    ⟨hp_reflect_minor w axes.2.1 axes.2.2 h.1,
     hp_reflect_minor w axes.1 axes.2.1 h.2.2,
     hp_reflect_minor w axes.2.2 axes.1 h.2.1⟩
  exact hp_first_dot w flip ai ck bj (an_swap w jk)

theorem hp_sign_sum (w : rw_marked Q e o f M D P)
    (ax : hs_sign Q o sign a x) (by' : hs_sign Q o sign b y) (ab : IntrinsicSum Q a b t) :
    ∃ z, IntrinsicSum Q x y z ∧ hs_sign Q o sign z t := by
  cases sign with
  | true => exact ⟨t,(ag_rows w ax by' am_refl).mp ab,am_refl⟩
  | false =>
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨z,nz,_⟩ := am_total w (an_axis w en).1 t
    exact ⟨z,ag_distrib w ab ((an_left w en).mpr ax) ((an_left w en).mpr by') nz,
      an_swap w ((an_left w en).mp nz)⟩

/-- Evaluate the signed pairing against a corrected triple. The two sign
    changes cancel, leaving the original three-term determinant expansion. -/
theorem hp_expansion (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t)
    (sum : IntrinsicSum Q i t r) : hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨ha,_,af,ax⟩ := xa
  obtain ⟨_,_,tf,tz⟩ := zt
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  have bu := hs_sign_star w (am_star_rev w di) ib du
  have cv := hs_sign_star w (am_star_rev w ej) jc ev
  obtain ⟨p,bp,_⟩ := am_total w ha.2.1 u
  obtain ⟨q,cq,_⟩ := am_total w ha.2.2 v
  obtain ⟨h,pq,ht⟩ := hp_sign_sum w (hs_sign_scale w du bj bp) (hs_sign_scale w ev ck cq) jk
  exact ⟨C.1,i,h,t,am_star_rev w ca,ai,ap_formula w ax af tz tf bu cv bp cq pq,ht,sum⟩

theorem hp_incidence (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) (zt : hp_coords Q e o f T z)
    (h : hp_wedge Q e o A B C) (ct : hp_correct Q e o sign C T) :
    hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o := by
  have eval {U : X × X × X} {v : X} (vu : hp_coords Q e o f U v)
      (zero : ∀ {i j k t : X}, am_mul Q e o U.1 C.1 i → am_mul Q e o U.2.1 C.2.1 j →
        am_mul Q e o U.2.2 C.2.2 k → IntrinsicSum Q j k t → IntrinsicSum Q i t o) :
      hs_pair Q e o sign U.1 v T.1 z o := by
    obtain ⟨i,ai,_⟩ := am_total w vu.1.1 C.1
    obtain ⟨j,bj,_⟩ := am_total w vu.1.2.1 C.2.1
    obtain ⟨k,ck,_⟩ := am_total w vu.1.2.2 C.2.2
    obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
    exact hp_expansion w vu zt ct ai bj ck jk (zero ai bj ck jk)
  exact ⟨eval xa (hp_first_dot w h),eval yb (hp_second_dot w yb.1 h)⟩

theorem hp_construct (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ C T z, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T ∧ hp_coords Q e o f T z ∧
      hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o ∧
      (hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o)) := by
  obtain ⟨C,h⟩ := hp_total w xa.1 B
  obtain ⟨T,ct,axes⟩ := hp_correct_total w sign (hp_wedge_axes w yb.1 h)
  obtain ⟨z,zt⟩ := hp_coords_total w axes
  have both := hp_incidence w xa yb zt h ct
  exact ⟨C,T,z,h,ct,zt,both.1,both.2,hp_zero w ct⟩

#print axioms hp_cycle
#print axioms hp_first_dot
#print axioms hp_reflect_minor
#print axioms hp_second_dot
#print axioms hp_sign_sum
#print axioms hp_expansion
#print axioms hp_incidence
#print axioms hp_construct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
