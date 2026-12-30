import BHsMix
import BHsSum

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

variable {L₁ F₁ f₁ V₁ : X}

/-- A finite comparison of two consecutive signed readings at one
    common scale. Both inputs cover only the indicated prefix. -/
theorem bhs_mass (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e f₁)
    (four : am_mul Q e o d d p) (twelve : am_mul Q e o p f₁ F₁)
    (Fm : am_mul Q e o F₁ m k) (pk : am_mul Q e o p k k₁)
    (before : ∀ D g, rc_count Q e o D → ¬ SameRow Q D o → Within Q e o D n →
      BOTotal Q e o G D g → BEBox Q e o k₁ a D g)
    (after : ∀ D g, rc_count Q e o D → ¬ SameRow Q D o → Within Q e o D n →
      BOTotal Q e o (BODiv Q e o G) D g → BEBox Q e o k a D g)
    (hl : rc_count Q e o l) (mass : BOScan Q e o (BCnPart Q e o G l) o n v)
    (mV : am_mul Q e o m v V₁) (al : am_mul Q e o a l L₁) : Box Q e o V₁ L₁ := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hf := rc_succ hd three
  have hk := count_mul w (count_mul w (count_mul w hd hd four) hf twelve) hm Fm
  have hL := count_mul w ha hl al
  obtain ⟨s,hs,nn⟩ := cd_mul w hn hn
  obtain ⟨t,ht,ns⟩ := cd_mul w hn hs
  obtain ⟨j,hj,Lt⟩ := cd_mul w hL ht
  obtain ⟨z,jj⟩ := plus j j
  obtain ⟨Z,zz⟩ := plus z z
  obtain ⟨c,vol⟩ := bo_exists w (bo_sum_data w (bo_sum_data w (ba_ones w))) (rc_null am_refl) hn
  obtain ⟨b,cc⟩ := plus c c
  have hc := (bcn_cube w hn vol nn ns).1
  have hb := count_add w hc hc cc
  obtain ⟨q,_,wt⟩ := cd_mul w hf hb
  have tq := bcn_volume w hn nn ns vol two three cc wt
  obtain ⟨u,read⟩ := bo_exists w
    (bo_sum_data w (bo_sum_data w (bo_repeat_data w data))) (rc_null am_refl) hn
  obtain ⟨i,hi,kl⟩ := cd_mul w hk hl
  obtain ⟨r,hr,kb⟩ := cd_mul w hk hb
  obtain ⟨x,iu,_⟩ := am_total w (cd_axis w hi) u
  obtain ⟨y,rv,_⟩ := am_total w (cd_axis w hr) v
  obtain ⟨g,yg,bound⟩ := bhs_mix w data hn nz hl ha nn ns al Lt jj vol cc read mass
    hk kl kb iu rv two four pk before
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨A,_,at'⟩ := cd_mul w ha ht
  have small := bhs_sum w hn ha hk nn ns at' after read ku
  have lA := bhc_assoc w (aq_comm w al (cd_axis w hl)) at' Lt
  have lU := bhc_assoc w (aq_comm w kl (cd_axis w hl)) ku iu
  have xj := bq_box_mul w (be_self w hl) small lU lA
  have xz := be_extent w (show Within Q e o j z from ⟨j,hj,jj⟩) xj
  exact bcn_normalize w two three four twelve hm Fm hL (bcn_whole w data mass)
    hb ht (aq_live w ns nz (aq_live w nn nz nz)) wt tq Lt jj kb rv mV zz
    (bq_box_diff w xz bound yg zz)

#print axioms bhs_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
