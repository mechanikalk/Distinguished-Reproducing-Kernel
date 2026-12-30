import BLoDirection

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


/-- A whole bounded interval of endpoints is excluded at once. The
    candidates and the positive previous layer may depend on the prime. -/
theorem blo_escape (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hc : rc_count Q e o c) :
    BVOutside Q e o (fun p =>
      ∀ i G j m g q v n r a b x y z,
      BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
      BGbEight Q e m → rc_count Q e o g → IntrinsicSum Q g e p →
      rpow_at Q e o g i q → rpow_at Q e o p j v →
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n c →
      ¬ BLoLine Q e o A B r m q v p n G a b x y z) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,hu,cc⟩ := cd_mul w hc hc
  obtain ⟨l,uu⟩ := plus u u
  obtain ⟨d,le⟩ := plus l e
  refine bv_map (bce_after w (rc_succ (count_add w hu hu uu) le)) ?_
  intro p hp dp i G j m g q v n r a b x y z path ni eight hf fe fy pv hn nn nc line
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,pass,_⟩,_⟩ := line
  obtain ⟨t,tri⟩ := (bo_sum_data w (bo_sum_data w (ba_ones w))).1 n hn nn
  obtain ⟨h',tt⟩ := plus t t
  obtain ⟨_,_,sq⟩ := cd_mul w hn hn
  obtain ⟨ht,_,ts,_⟩ := bgb_triangle w hn nn sq tri tt
  have ht' := count_add w ht ht tt
  obtain ⟨hm,nm⟩ := bgb_size w eight
  obtain ⟨a',_,mg⟩ := cd_mul w hm hf
  obtain ⟨b',_,mt⟩ := cd_mul w hm ht
  obtain ⟨k,tb⟩ := plus t b'
  have ak := blo_limit w hA hB mask path ni eight hp hf fe fy pv hn nn pass t a' b' k tri mg mt tb
  obtain ⟨j',_,mh⟩ := cd_mul w hm ht'
  have inside := be_mono w ht (be_pos w hm nm) (am_one_right w (cd_axis w ht))
    (aq_comm w mt (cd_axis w ht))
  have kj := bds_harmonic_add w inside (bo_inside w) tb (ag_distrib w tt mt mt mh)
  have gh := be_order w hm nm hf ht' mg mh (within_trans w ak kj)
  have tu := within_trans w ts (be_both w hn hc nc sq cc)
  have gl := within_trans w gh (bds_harmonic_add w tu tu tt uu)
  exact read_no_back w dp (bds_harmonic_add w gl (bo_inside w) fe le)

#print axioms blo_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
