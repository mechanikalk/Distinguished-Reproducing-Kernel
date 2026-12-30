import OPSpanGrowthBase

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

/-- At every length J = j+2 from five onwards, J⁴ < p^j
    whenever the base is at least twelve. Induct on the gap
    between five and the given length. -/
theorem op_span_growth {F T J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (twelve : am_mul Q e o t l T) (hp : rc_count Q e o p) (tp : Within Q e o T p)
    (hj : rc_count Q e o J) (jd : IntrinsicSum Q j d J) (fj : Within Q e o F J)
    (pow : rpow_at Q e o p j a) (jj : am_mul Q e o J J x)
    (sq : am_mul Q e o x x y) : Smaller Q e o y a := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hf := rc_succ hl five
  have nt := aq_live w twelve (roc_live w hd three) (roc_live w ht four)
  have lp := within_trans w (divisor_within w hl nt
    ⟨t,ht,aq_comm w twelve (cd_axis w hl)⟩) tp
  have np : ¬ SameRow Q p o := by
    obtain ⟨b,hb,tb⟩ := tp
    exact fun po => nt (ro_proper w (roc_nonnegative w (count_mul w ht hl twelve))
      (roc_nonnegative w hb) ((ag_rows w am_refl am_refl po).mp tb)).1
  have tf := az_rotate w four two five
  obtain ⟨q,hq,fq⟩ := fj
  refine rc_induct hq (fun i => ∀ K k u r s, rc_count Q e o K →
    IntrinsicSum Q F i K → IntrinsicSum Q k d K → rpow_at Q e o p k u →
    am_mul Q e o K K r → am_mul Q e o r r s → Smaller Q e o s u)
    ?_ ?_ J j a x y hj fq jd pow jj sq
  · intro i io K k u r s _ fi kd pk kk rr
    have fk := (rc_add_zero w io).mp fi
    have tk := law.cancel (an_swap w tf) (an_swap w kd) fk
    exact op_span_growth_base w two three four five twelve hp np tp
      (rpow_move w pk am_refl (am_rev tk) am_refl)
      (am_move w kk (am_rev fk) (am_rev fk) am_refl) rr
  intro i n hi ih ie K k u r s _ fn kd pk kk rr
  obtain ⟨I,fi⟩ := plus F i
  obtain ⟨h,ti⟩ := plus t i
  have hI := count_add w hf hi fi
  have dh := az_rotate w (an_swap w tf) ti fi
  have ik := bezout_translate w ie fi fn
  obtain ⟨v,he⟩ := plus h e
  have vk := law.cancel (az_rotate w dh he ik) (an_swap w kd) am_refl
  have hk := (ag_rows w am_refl am_refl vk).mp he
  obtain ⟨b,_,ph,_⟩ := rpow_total w (cd_axis w hp) (count_add w ht hi ti)
  obtain ⟨c,hc,ii⟩ := cd_mul w hI hI
  obtain ⟨g,_,cc⟩ := cd_mul w hc hc
  have low := within_trans w (show Within Q e o t F from ⟨d,hd,tf⟩)
    (show Within Q e o F I from ⟨i,hi,fi⟩)
  exact op_span_growth_step w two three four hp np lp hI low ik ii cc kk rr
    (op_period_power_count w hp ph) ((rpow_step w ph hk).mp pk)
    (ih I h b c g hI fi (an_swap w dh) ph ii cc)

#print axioms op_span_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
