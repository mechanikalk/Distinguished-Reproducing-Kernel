import OPGapRun

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If the norm at r is p times 2t and x = p+r, advancing by t
    gives the norm t(2x+t). The new input itself witnesses the root. -/
theorem op_factor_root (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hp : rc_count Q e o p) (hr : rc_count Q e o r)
    (pr : IntrinsicSum Q p r x) (dx : IntrinsicSum Q x x u)
    (rr : am_mul Q e o r r c) (ce : IntrinsicSum Q c e s)
    (pg : am_mul Q e o p g s) (ht : rc_count Q e o t)
    (tt : IntrinsicSum Q t t g) (ut : IntrinsicSum Q u t z) : TurnRoot Q e o z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨y,rt⟩ := plus r t
  have hy := count_add w hr ht rt
  obtain ⟨m,pp⟩ := plus p p
  obtain ⟨k,ry⟩ := plus r y
  obtain ⟨h,xt⟩ := plus x t
  have py := az_rotate w pr rt xt
  have mk := raq_medial w pr py pp ry (az_rotate w dx xt ut)
  obtain ⟨a,_,pa⟩ := cd_mul w hp ht
  obtain ⟨b,_,mb⟩ := cd_mul w (count_add w hp hp pp) ht
  have bs := law.single (ad_right w law pp pa pa mb) (ag_distrib w tt pa pa pg)
  have mt := am_move w mb am_refl am_refl bs
  obtain ⟨i,_,ri⟩ := cd_mul w hr ht
  obtain ⟨j,_,yj⟩ := cd_mul w hy ht
  obtain ⟨l,_,rl⟩ := cd_mul w hr hy
  obtain ⟨n,_,kn⟩ := cd_mul w (count_add w hr hy ry) ht
  obtain ⟨d,_,yy⟩ := cd_mul w hy hy
  obtain ⟨v,de⟩ := plus d e
  have ci := ag_distrib w rt rr ri rl
  have lj := ag_distrib w rt (aq_comm w rl (cd_axis w hy)) yj yy
  have ij := ad_right w law ry ri yj kn
  have sn := bezout_translate w (az_rotate w ci ij lj) (an_swap w ce) (an_swap w de)
  obtain ⟨q,_,zt⟩ := cd_mul w (count_add w (count_add w hx hx dx) ht ut) ht
  have qv := law.single (ad_right w law mk mt kn zt) sn
  exact ⟨y,d,v,hy,yy,de,t,ht,am_move w zt am_refl am_refl qv⟩

/-- Removing the smaller factor p from x leaves r. The norm at r
    equals p times the positive excess of p+q over twice x. -/
theorem op_factor_residual (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (px : Within Q e o p x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (pq : am_mul Q e o p q b) (dx : IntrinsicSum Q x x u) :
    ∃ g j, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q p q j ∧
      IntrinsicSum Q u g j ∧ ∃ r h s, rc_count Q e o r ∧ IntrinsicSum Q p r x ∧
        am_mul Q e o r r h ∧ IntrinsicSum Q h e s ∧ am_mul Q e o p g s := by
  obtain ⟨r,hr,pr⟩ := px
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨c,hc,rr⟩ := cd_mul w hr hr
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨m,rx⟩ := plus r x
  have hm := count_add w hr hx rx
  obtain ⟨i,_,pi⟩ := cd_mul w hp hm
  obtain ⟨k,_,rk⟩ := cd_mul w hr hx
  obtain ⟨l,_,rl⟩ := cd_mul w hr hp
  obtain ⟨n,_,xn⟩ := cd_mul w hx hp
  have cl := ag_distrib w (an_swap w pr) rr rl rk
  have kn := ag_distrib w (an_swap w pr) (aq_comm w rk (cd_axis w hx)) xn xx
  have ln := ad_right w law rx rl xn (aq_comm w pi (cd_axis w hm))
  have si := bezout_translate w (az_rotate w cl ln kn) (an_swap w ce) (an_swap w ae)
  obtain ⟨g,hg,pg⟩ := cd_diff w hp (rc_succ hc ce) ⟨m,hm,pi⟩ ⟨q,hq,pq⟩ (an_swap w si)
  have ng : ¬ SameRow Q g o := fun go' => roc_live w hc ce ((am_zero w pg).mpr (.inr go'))
  obtain ⟨y,mg⟩ := plus m g
  obtain ⟨v,_,py⟩ := cd_mul w hp (count_add w hm hg mg)
  have yq := (am_cancel w np py pq).mpr (law.single (ag_distrib w mg pi pg py) (an_swap w si))
  obtain ⟨j,pj⟩ := plus p q
  have ug := bezout_translate w ((ag_rows w am_refl am_refl yq).mp mg) (az_rotate w pr rx dx) pj
  exact ⟨g,j,hg,ng,pj,ug,r,c,s,hr,pr,rr,ce,pg⟩

/-- Each half of this same excess supplies a root at twice x plus
    the half. The original residual norm remains available as well. -/
theorem op_factor_gap (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (px : Within Q e o p x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (pq : am_mul Q e o p q b) (dx : IntrinsicSum Q x x u) :
    ∃ g j, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q p q j ∧
      IntrinsicSum Q u g j ∧
      (∃ r h s, rc_count Q e o r ∧ IntrinsicSum Q p r x ∧ am_mul Q e o r r h ∧
        IntrinsicSum Q h e s ∧ am_mul Q e o p g s) ∧
      ∀ t z, rc_count Q e o t → IntrinsicSum Q t t g → IntrinsicSum Q u t z →
        TurnRoot Q e o z := by
  obtain ⟨g,j,hg,ng,pj,ug,r,h,s,hr,pr,rr,he,pg⟩ :=
    op_factor_residual w hx hp np hq px xx ae pq dx
  exact ⟨g,j,hg,ng,pj,ug,⟨r,h,s,hr,pr,rr,he,pg⟩,
    fun _ _ => op_factor_root w hx hp hr pr dx rr he pg⟩

#print axioms op_factor_root
#print axioms op_factor_residual
#print axioms op_factor_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
