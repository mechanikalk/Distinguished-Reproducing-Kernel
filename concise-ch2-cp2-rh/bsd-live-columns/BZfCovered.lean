import BZfCross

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- At a covered prime the two weights are exactly p−1 and p−2.
    The nonunit, exclusion, gap and both square bounds hold together. -/
theorem bzf_covered (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (avoid : BSpAvoid Q e o r p) (cover : BACovers Q e o p h)
    (hm : rc_count Q e o m) (mj : IntrinsicSum Q m e j) (jk : IntrinsicSum Q j e k)
    (kp : Within Q e o k p) :
    BZcMoment Q e o m r p (BODiv Q e o (BUCoeff Q e o A B h)) := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have one := bxz_prefix_div w law hp.1 hp.2.1 cover
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have path : BORepeat Q e o (BUCoeff Q e o A B h) e (BODiv Q e o (BUCoeff Q e o A B h)) :=
    bo_more (bo_begin am_refl) step
  have data := (bo_layer w (bu_data w law) path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨_,_,_,_,_,_,_,a,b,q,_,_,_,_,_,_,_,_,wa,wb,proper,bq,_⟩ :=
    bzb_jump w hA hB mask path hp.1 hp.2.1 hp.2.2.1
  have ap := an_swap w (bl_prime w data unit (bl_data w data) (bl_reproduce w data unit) hp one wa)
  have weights := bl_data w (bo_repeat_data w data)
  have oe : rpow_at Q e o p o e := (rpow_zero_iff w (cd_axis w hp.1) am_refl).mpr am_refl
  have qe := am_rev (bsz_power w weights hp oe (am_one_right w (cd_axis w hp.1))
    (bo_initial w (cd_self w (count_one w)) (bl_weight_one w)) proper)
  have ba := (ag_rows w am_refl qe am_refl).mp bq
  obtain ⟨d,hd,kd⟩ := kp
  obtain ⟨x,mx⟩ := (an_group w).reversible.toProbeSum.total m d
  obtain ⟨y,jy⟩ := (an_group w).reversible.toProbeSum.total j d
  have ya := rc_injective w (bp_swap w jk kd jy) ap am_refl
  have xb := rc_injective w (bp_swap w mj jy mx) ba ya
  have hb := count_move w (count_add w hm hd mx) xb
  have ha := rc_succ hb ba
  have mb : Within Q e o m b := ⟨d,hd,(ag_rows w am_refl am_refl xb).mp mx⟩
  have ab : Within Q e o b a := ⟨e,count_one w,ba⟩
  have ma := within_trans w mb ab
  have high : Within Q e o a p := ⟨e,count_one w,ap⟩
  have mp := within_trans w ma high
  obtain ⟨v,_,sq⟩ := cd_mul w hp.1 hp.1
  obtain ⟨u,_,mu⟩ := cd_mul w hm ha
  obtain ⟨z,_,mz⟩ := cd_mul w hm hb
  exact ⟨hp.1,hp.2.1,hp.2.2.1,avoid,a,b,u,z,v,q,wa,wb,sq,ha,hb,ma,mb,
    mu,bmo_mul w hm hp.1 mp high mu sq,mz,bmo_mul w hm hp.1 mp (within_trans w ab high) mz sq,
    proper,bq,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev qe)⟩,
    fun _ => qe,fun no => (no hp).elim⟩

#print axioms bzf_covered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
