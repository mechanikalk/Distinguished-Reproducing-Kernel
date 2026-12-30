import BJtReturn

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

/-- One row after c is uniformly negligible on the square scale at c.
    The cutoff has no dependence on a prime, a column or a descent. -/
theorem bqt_error (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i H)
    (hm : rc_count Q e o m) :
    ∃ b, rc_count Q e o b ∧ ∀ c j r, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → IntrinsicSum Q c e j → H j r → BEBox Q e o m e c r := by
  obtain ⟨L',hL,_,bound⟩ := bcv_linear w hA hB mask nh path
  obtain ⟨k,hk,mL⟩ := cd_mul w hm hL
  obtain ⟨b,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have hb := count_add w hk hk kk
  refine ⟨b,hb,?_⟩
  intro c j r hc nc bc cj hit
  have hj := rc_succ hc cj
  obtain ⟨v,_,Lj⟩ := cd_mul w hL hj
  obtain ⟨u,mr,_⟩ := am_total w (cd_axis w hm) r
  obtain ⟨a,_,kj⟩ := cd_mul w hk hj
  have small := bq_box_mul w (be_self w hm)
    (bound j r v hj (roc_live w hc cj) hit Lj) mr (bhc_assoc w mL Lj kj)
  obtain ⟨x,_,kc⟩ := cd_mul w hk hc
  obtain ⟨y,_,cb⟩ := cd_mul w hc hb
  obtain ⟨d,_,cc⟩ := cd_mul w hc hc
  have ck := aq_comm w kc (cd_axis w hc)
  have ka := ag_distrib w cj kc (am_one_right w (cd_axis w hk)) kj
  have ky := ag_distrib w kk ck ck cb
  have kx := be_mono w hk (be_pos w hc nc) (am_one_right w (cd_axis w hk)) kc
  have ay := bds_harmonic_add w (bo_inside w) kx ka ky
  exact ⟨u,d,d,mr,cc,am_one_left,
    be_extent w (within_trans w ay (be_mono w hc bc cb cc)) small⟩

#print axioms bqt_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
