import OPCrowdJoin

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

variable {A : X → X → Prop} {B S : X → Prop} {H L : X}

/-- Process the labels in descending order. A label with H
    witnesses qualifies every mark carrying it. At any other
    label fewer than H marks need be discarded. -/
theorem op_crowd_fan_prune (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hL : rc_count Q e o L) (hh : rc_count Q e o h)
    (HL : am_mul Q e o H L h) (dbl : IntrinsicSum Q h h j)
    (prod : OPRowProduct Q e o S n v) (jn : Smaller Q e o j n)
    (lab : ∀ p a a', A p a → SameRow Q a a' → A p a')
    (accept : ∀ a R y, OPResidueBand Q e o L a → OPRowProduct Q e o R H y →
      (∀ r, R r → A r a) → ∀ p, A p a → B p)
    (labels : ∀ p, S p → ∃ a, OPResidueBand Q e o L a ∧ A p a) :
    ∃ R k u, OPRowProduct Q e o R k u ∧ Smaller Q e o h k ∧ ∀ p, R p → S p ∧ B p := by
  refine rc_induct hL (fun l => Within Q e o l L → ∀ x r i u (S : X → Prop),
    am_mul Q e o H l x → IntrinsicSum Q h x r → OPRowProduct Q e o S i u → Smaller Q e o r i →
    (∀ p, S p → B p ∨ ∃ a, OPResidueBand Q e o l a ∧ A p a) →
    ∃ R k v, OPRowProduct Q e o R k v ∧ Smaller Q e o h k ∧ ∀ p, R p → S p ∧ B p)
    ?_ ?_ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ h j n v S HL dbl prod jn
      (fun p sp => .inr (labels p sp))
  · intro l lo _ x r i u S Hl hx prod ri all
    have hr := (rc_add_zero w ((am_zero w Hl).mpr (.inr lo))).mp hx
    have hi := op_limit_strict w hh (op_row_counts w prod).1
      (show Within Q e o h r from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr hr⟩) ri
    refine ⟨S,i,u,prod,hi,fun p sp => ⟨sp,(all p sp).resolve_right ?_⟩⟩
    rintro ⟨a,⟨ha,na,g,hg,ag⟩,_⟩
    exact na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl lo).mp ag)).1
  intro l m hl ih lm mL x r i u S Hm hx prod ri all
  have lL := within_trans w (show Within Q e o l m from ⟨e,count_one w,lm⟩) mL
  obtain ⟨b,hb,Hl⟩ := cd_mul w hH hl
  obtain ⟨g,hg⟩ := (an_group w).reversible.toProbeSum.total h b
  have cg := count_add w hh hb hg
  have gH := bezout_translate w (ag_distrib w lm Hl (am_one_right w (cd_axis w hH)) Hm) hg hx
  have pick : ∀ p, S p → A p m ∨ B p ∨ ∃ a, OPResidueBand Q e o l a ∧ A p a := by
    intro p sp
    rcases all p sp with done'|⟨a,band,hit⟩
    · exact .inr (.inl done')
    rcases hs_row_cases w a m with eq|diff
    · exact .inl (lab p a m hit eq)
    exact .inr (.inr ⟨a,(op_band_remove w lm).mpr ⟨band,diff⟩,hit⟩)
  obtain ⟨U,V,j,k,y,z,jk,first,rest,left,right⟩ := op_crowd_split w prod pick
  rcases op_bound w hH (op_row_counts w first).1 with Hj|jH
  · obtain ⟨R,v,part,sub⟩ := op_crowd_trim w hH first Hj
    have good := accept m R v ⟨rc_succ hl lm,roc_live w hl lm,mL⟩ part
      (fun p hit => (left p (sub p hit)).2)
    have gi := op_limit_strict w cg (op_row_counts w prod).1 ⟨H,hH,gH⟩ ri
    exact ih lL b g i u S Hl hg prod gi
      (fun p sp => (pick p sp).elim (fun hit => .inl (good p hit)) id)
  have gk := (op_bound w (op_row_counts w rest).1 cg).resolve_left fun kg => by
    obtain ⟨a,ha,_,ja⟩ := jH
    exact read_no_back w ri (op_limit_add w kg ⟨a,ha,ja⟩ (an_swap w jk) gH)
  obtain ⟨R,t,v,part,ht,sub⟩ := ih lL b g k z V Hl hg rest gk (fun p vp => (right p vp).2)
  exact ⟨R,t,v,part,ht,fun p hit => ⟨(right p (sub p hit).1).1,(sub p hit).2⟩⟩

#print axioms op_crowd_fan_prune
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
