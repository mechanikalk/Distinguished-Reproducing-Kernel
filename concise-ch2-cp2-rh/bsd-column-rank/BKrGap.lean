import BKrBand
import BKrLoss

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Dominate any prescribed number of copies of the actual change
    made by a positive number of passes. Both totals retain the higher powers. -/
theorem bkr_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (band : BKrBand Q e o G H t g k)
    (ind : BUIndependent Q e o A B e) :
    ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z u v q, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      IntrinsicSum Q x u y → am_mul Q e o m u v → IntrinsicSum Q x v q → Smaller Q e o q z := by
  intro m hm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,mk⟩ := cd_mul w hm hk
  obtain ⟨l,al⟩ := plus a e
  have hl := rc_succ ha al
  obtain ⟨b,hb,late⟩ := bkr_loss w hA hB mask nh two prime path ht nt ind hl
  obtain ⟨c,hc,grow⟩ := bpg_growth w ht nt (count_one w)
  obtain ⟨j,hj,bj,cj⟩ := bzk_gather w hb hc
  refine ⟨j,hj,?_⟩
  intro n x y z u v q hn nn jn first last marked xu mv xv
  obtain ⟨p,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht)))
    (rc_null am_refl) hn
  obtain ⟨r,hr,sq⟩ := cd_mul w hn hn
  have rp := grow n p r r hn (within_trans w cj jn) unit sq am_one_left
  obtain ⟨α,kp,_⟩ := am_total w (cd_axis w hk) p
  obtain ⟨β,ap,_⟩ := am_total w (cd_axis w ha) p
  obtain ⟨γ,lp,_⟩ := am_total w (cd_axis w hl) p
  obtain ⟨δ,xa⟩ := plus x α
  have yd := (band n x y p hn first last unit).2 α δ kp xa
  have va := be_mono w hm (be_skip w (an_swap w xu) (an_swap w xa) yd) mv (bhc_assoc w mk kp ap)
  obtain ⟨η,xg⟩ := plus x γ
  have gz := late n p x z γ η hn (within_trans w bj jn) unit first marked lp xg
  obtain ⟨θ,qr⟩ := plus q r
  have ap' := ad_right w (an_group w) al ap am_one_left lp
  obtain ⟨κ,vr⟩ := plus v r
  exact bh_up w ⟨r,hr,aq_live w sq nn nn,qr⟩
    (within_trans w (bds_harmonic_add w (bo_inside w) (bds_harmonic_add w va rp vr ap') (az_rotate w xv vr qr) xg) gz)

#print axioms bkr_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
