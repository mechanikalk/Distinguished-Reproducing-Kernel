import OPIndexFar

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

/-- Requiring the complementary norm at the very same h determines
    the multiplier exactly, without a bound or a primality assumption. -/
theorem op_lift_exact (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t d g) (tt : am_mul Q e o t t q)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c)
    (ce : IntrinsicSum Q c e s) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e n) : am_mul Q e o q n s ↔ SameRow Q t b := by
  constructor
  · intro qs
    have law := an_group w
    have plus := law.reversible.toProbeSum.total
    have hx := count_add w hh hh dbl
    have hb := rc_succ (count_mul w hx hx xx) ae
    have hq := count_mul w ht ht tt
    obtain ⟨j,u,r,m,ta,bj,th,rr,um⟩ := op_lift_expand w two ht td hh dbl gh xx ae zz ce
    obtain ⟨n',_,qn⟩ := cd_mul w hq (count_mul w hh hh h2)
    have nm := am_congr w (aq_quad w tt h2 th th qn) rr am_refl am_refl
    have qi := am_move w qn am_refl am_refl nm
    have mq := ag_distrib w ie qi (am_one_right w (cd_axis w hq)) qs
    have qu := law.cancel mq (an_swap w um) am_refl
    obtain ⟨k,te⟩ := plus t e
    have hk := rc_succ ht te
    obtain ⟨l,_,kt⟩ := cd_mul w hk ht
    obtain ⟨v,_,kb⟩ := cd_mul w hk hb
    obtain ⟨y,_,tb⟩ := cd_mul w ht hb
    have jt := ag_distrib w ae ta (am_one_right w (cd_axis w ht)) tb
    have tl := ad_right w law te tt am_one_left kt
    have tv := ad_right w law te tb am_one_left kb
    have ut := bezout_translate w jt bj (an_swap w tv)
    exact (am_cancel w (roc_live w ht te) kt kb).mpr
      (law.single ((ag_rows w qu am_refl am_refl).mp tl) ut)
  intro eq
  exact op_lift_factor w two hh dbl xx ((ag_rows w am_refl am_refl (am_rev eq)).mp ae)
    td tt gh zz ce h2 ie

#print axioms op_lift_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
