import OPFaceTransfer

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

/-- The power at k agrees with 1 + ra modulo t. -/
def OPCorrection (Q : X → X → Prop) (e o r t x k a : X) : Prop :=
  rc_count Q e o a ∧ ∃ y b c, rpow_at Q e o x k y ∧ am_mul Q e o r a b ∧
    IntrinsicSum Q e b c ∧ CongruentCount Q e o t y c

/-- Advance both powers together, retaining their agreement. -/
theorem op_correction_powers (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (xy : CongruentCount Q e o t x y) (hl : rc_count Q e o l) :
    ∃ p q, rpow_at Q e o x l p ∧ rpow_at Q e o y l q ∧ CongruentCount Q e o t p q := by
  obtain ⟨hx,hy⟩ := residue_counts w ht xy
  refine rc_induct hl (fun i => ∃ p q, rpow_at Q e o x i p ∧ rpow_at Q e o y i q ∧
    CongruentCount Q e o t p q) ?_ ?_
  · intro i io
    exact ⟨e,e,rpow_null (cd_axis w hx) io am_refl,rpow_null (cd_axis w hy) io am_refl,
      residue_refl w (count_one w) ht nt⟩
  rintro i j _ ⟨p,q,xp,yq,pq⟩ ij
  obtain ⟨u,xu,_⟩ := am_total w (cd_axis w hx) p
  obtain ⟨v,yv,_⟩ := am_total w (cd_axis w hy) q
  exact ⟨u,v,rpow_succ xp ij xu,rpow_succ yq ij yv,residue_mul w ht nt xy pq xu yv⟩

/-- Repeating the return l times multiplies the correction by l. -/
theorem op_correction_raise (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (sig : OPCorrection Q e o r t x k a) (hl : rc_count Q e o l)
    (kl : am_mul Q e o k l j) (al : am_mul Q e o a l b) :
    OPCorrection Q e o r t x j b := by
  obtain ⟨ha,y,g,c,xy,ra,eg,yc⟩ := sig
  have ht := count_mul w hr.1 hr.1 rr
  have nt := aq_live w rr hr.2.1 hr.2.1
  obtain ⟨p,q,yp,cq,pq⟩ := op_correction_powers w ht nt yc hl
  have hb := count_mul w ha hl al
  obtain ⟨u,_,rb⟩ := cd_mul w hr.1 hb
  obtain ⟨v,eu⟩ := (an_group w).reversible.toProbeSum.total e u
  have gl := am_compose w ra al rb
  have qv := op_square_linear w hr rr (count_mul w hr.1 ha ra) ⟨a,ha,ra⟩ eg cq gl eu
  exact ⟨hb,p,u,v,op_iterated_power w xy yp kl,rb,eu,residue_trans w ht pq qv⟩

/-- At a shared exponent the corrections add, since the product
    of the two excesses is a multiple of the square. -/
theorem op_correction_pair (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (left : OPCorrection Q e o r t x k a) (right : OPCorrection Q e o r t y k b)
    (xy : am_mul Q e o x y z) (ab : IntrinsicSum Q a b c) :
    OPCorrection Q e o r t z k c := by
  obtain ⟨ha,u,g,m,xu,ra,eg,um⟩ := left
  obtain ⟨hb,v,h,n,yv,rb,eh,vn⟩ := right
  have law := an_group w
  have ht := count_mul w hr.1 hr.1 rr
  have nt := aq_live w rr hr.2.1 hr.2.1
  have hg := count_mul w hr.1 ha ra
  have hh := count_mul w hr.1 hb rb
  have hm := count_add w (count_one w) hg eg
  have hn := count_add w (count_one w) hh eh
  have hc := count_add w ha hb ab
  obtain ⟨p,hp,rc⟩ := cd_mul w hr.1 hc
  obtain ⟨s,ep⟩ := law.reversible.toProbeSum.total e p
  have hs := count_add w (count_one w) hp ep
  have mh := bezout_translate w (ag_distrib w ab ra rb rc) eg ep
  obtain ⟨q,_,gh⟩ := cd_mul w hg hh
  obtain ⟨l,hl,tl⟩ := op_pair_dvd w hr.1 hh ⟨a,ha,ra⟩ ⟨b,hb,rb⟩ rr gh
  obtain ⟨i,_,mi⟩ := cd_mul w hm hh
  obtain ⟨j,_,mn⟩ := cd_mul w hm hn
  have hq := ad_right w law eg am_one_left gh mi
  have mj := ag_distrib w eh (am_one_right w (cd_axis w hm)) mi mn
  have sj := residue_add_multiple w hs ht nt hl tl (bezout_translate w hq mh mj)
  obtain ⟨d,uv,_⟩ := am_total w (rpow_axis w xu) v
  have dj := residue_mul w ht nt um vn uv mn
  exact ⟨hc,d,p,s,(rpow_product w xy xu yv).mpr uv,rc,ep,residue_trans w ht dj (residue_symm sj)⟩

#print axioms OPCorrection
#print axioms op_correction_powers
#print axioms op_correction_raise
#print axioms op_correction_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
