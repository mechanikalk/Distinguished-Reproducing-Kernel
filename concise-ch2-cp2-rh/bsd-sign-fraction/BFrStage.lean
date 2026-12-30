import BFrHit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Drop one unit of slope. A first violation anywhere on the
    shorter interval is itself a valid simultaneous endpoint. -/
theorem bfr_stage (w : rw_marked Q e o f M D P)
    (src : BOData Q e o R) (dst : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d q) (hc : rc_count Q e o c) (cq : am_mul Q e o c q l)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (tk : am_mul Q e o t k j) (jc : Within Q e o j c)
    (tail : ∀ b, rc_count Q e o b → ∃ a, rc_count Q e o a ∧
      ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
        am_mul Q e o t k l → BFrBand Q e o R b n k → BFrBand Q e o G a n l)
    (hb : rc_count Q e o b)
    (two : IntrinsicSum Q e e p) (pd : Within Q e o p d)
    (hr : rc_count Q e o r) (er : Within Q e o e r)
    (rs : IntrinsicSum Q r e s) (prior : BFrStage Q e o R G b d k l s) :
    BFrStage Q e o R G b d k l r := by
  obtain ⟨a,ha,old⟩ := prior
  obtain ⟨v,hv,pass⟩ := tail a ha
  obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b v
  have hh := count_add w hb hv bv
  obtain ⟨u,hu,dr⟩ := cd_mul w hd hr
  have nr : ¬ SameRow Q r o := by
    obtain ⟨z,hz,ez⟩ := er
    intro ro
    exact am_one_live w (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl ro).mp ez)).1
  obtain ⟨i,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have su := within_trans w (bds_harmonic_add w (bo_inside w) er rs rr)
    (be_mono w hr pd (aq_comm w ((ri_double w two).mpr rr) (cd_axis w hr))
      (aq_comm w dr (cd_axis w hr)))
  refine ⟨h,hh,?_⟩
  intro n hn
  obtain ⟨N',hN,dn⟩ := cd_mul w hd hn
  rcases old N' hN with stop|cap
  · exact .inl stop
  rcases bfr_band_cases w src hh hr hn with done|⟨m,x,y,hm,nm,hm',mn,read,rm,z,hz,_,yz⟩
  · exact .inr done
  obtain ⟨M',_,dm⟩ := cd_mul w hd hm
  have hx := (biv_seen w read (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨X',_,kx⟩ := cd_mul w hk hx
  have xX := be_mono w hx (be_pos w hk nk) (am_one_right w (cd_axis w hx)) (aq_comm w kx (cd_axis w hx))
  have mM := be_mono w hm (be_pos w hd nd) (am_one_right w (cd_axis w hm)) (aq_comm w dm (cd_axis w hm))
  have vM := within_trans w ⟨b,hb,an_swap w bv⟩ (within_trans w hm' mM)
  refine .inl (bfr_hit w dst hd dd hc cq ht hk tk jc hr er hm nm
    (within_trans w ⟨v,hv,bv⟩ hm') read rm kx (within_trans w ⟨z,hz,yz⟩ xX) dr dm ?_)
  intro V' Z' g tg
  exact pass N' u g hN hu (aq_live w dr nd nr) tg
    (bfr_band_more w (rc_succ hr rs) su cap) M' Z' V' (count_mul w hd hm dm)
    vM (be_mono w hd mn dm dn)

/-- At slope one, a late coprime peak closes the comparison. -/
theorem bfr_last (w : rw_marked Q e o f M D P)
    (dst : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d q) (hc : rc_count Q e o c) (cq : am_mul Q e o c q l)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k)
    (tk : am_mul Q e o t k j) (jc : Within Q e o j c)
    (tail : ∀ b, rc_count Q e o b → ∃ a, rc_count Q e o a ∧
      ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
        am_mul Q e o t k l → BFrBand Q e o R b n k → BFrBand Q e o G a n l)
    (hb : rc_count Q e o b)
    (peaks : BMdPeaks Q e o R k) (stage : BFrStage Q e o R G b d k l e) :
    BFrStop Q e o R G b d k l := by
  obtain ⟨a,ha,old⟩ := stage
  obtain ⟨v,hv,pass⟩ := tail a ha
  obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b v
  obtain ⟨m,x,y,hm,nm,hm',read,kx,my⟩ := peaks h (count_add w hb hv bv)
  obtain ⟨n,hn,dm⟩ := cd_mul w hd hm
  rcases old n hn with hit|cap
  · exact hit
  have mn := be_mono w hm (be_pos w hd nd) (am_one_right w (cd_axis w hm)) (aq_comm w dm (cd_axis w hm))
  refine bfr_hit w dst hd dd hc cq ht hk tk jc (count_one w) (bo_inside w) hm nm
    (within_trans w ⟨v,hv,bv⟩ hm') read am_one_left kx my (am_one_right w (cd_axis w hd)) dm ?_
  intro V' Z' g tg
  exact pass n d g hn hd nd tg (bfr_band_more w (count_one w) (be_pos w hd nd) cap)
    n Z' V' hn (within_trans w ⟨b,hb,an_swap w bv⟩ (within_trans w hm' mn)) (bo_inside w)

#print axioms bfr_stage
#print axioms bfr_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
