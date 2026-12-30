import BEnReturn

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

/-- Restore the finitely many primes dividing t. The extra
    contribution is bounded uniformly over the index a. -/
theorem bpf_restore (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (cut : BODiv Q e o (BPgUnit Q e o t) a x)
    (all : BODiv Q e o (BPgUnit Q e o e) a y) :
    ∃ z, IntrinsicSum Q x z y ∧ rc_count Q e o z ∧
      (¬ SameRow Q t o → Within Q e o z t) := by
  have he := count_one w
  have src := bpg_block w he ht
  obtain ⟨z,extra⟩ := (bo_repeat_data w src).1 a ha na
  have split := bpg_split w he ht (show CountDvd Q e o e t from ⟨t,ht,am_one_left⟩)
  exact ⟨z,bpg_div_add w (bpg_unit w ht) src (bpg_unit w he) split a x z y ha na cut extra all,
    bsz_div_scan w (bpg_block_pos w) extra,fun nt => bhw_block_cap w ht nt extra⟩

theorem bpf_linear (w : rw_marked Q e o f M D P) (linear : BGrLinear Q e o c G)
    (a y b : X) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (size : BSmSize Q e o G a y) (ca : am_mul Q e o c a b) :
    rc_count Q e o y ∧ Within Q e o y b := by
  refine ⟨size.1,bk_upper w (bsm_charge w (count_one w) size am_one_left ?_)⟩
  intro z l az el
  exact bo_box w (am_congr w am_one_left el am_refl am_refl) (linear a z b ha na az ca)

/-- The same constant works with every exclusion, in particular with
    the equation's own mask. No exceptional primes need be discarded. -/
theorem bpf_mask (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : IntrinsicSum Q d t k)
    (linear : BGrLinear Q e o c G)
    (save : ∀ a x y u b v, rc_count Q e o a → ¬ SameRow Q a o →
      BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y →
      am_mul Q e o x y u → am_mul Q e o c a b → am_mul Q e o d b v → Within Q e o u v)
    (hh : rc_count Q e o h) :
    ∀ a x y u b v, rc_count Q e o a → ¬ SameRow Q a o →
      BODiv Q e o (BPgUnit Q e o h) a x → BSmSize Q e o G a y →
      am_mul Q e o x y u → am_mul Q e o c a b → am_mul Q e o k b v → Within Q e o u v := by
  intro a x y u b v ha na read size xy ca kb
  have hb := count_mul w hc ha ca
  obtain ⟨hy,yb⟩ := bpf_linear w linear a y b ha na size ca
  obtain ⟨p,full⟩ := (bo_repeat_data w (bpg_unit w (count_one w))).1 a ha na
  obtain ⟨q,cut⟩ := (bo_repeat_data w (bpg_unit w ht)).1 a ha na
  obtain ⟨r,xr,hr,_⟩ := bpf_restore w hh ha na read full
  obtain ⟨s,qs,hs,cap⟩ := bpf_restore w ht ha na cut full
  obtain ⟨g,_,py⟩ := cd_mul w (bsz_div_scan w (bpg_pos w) full) hy
  obtain ⟨i,_,qy⟩ := cd_mul w (bsz_div_scan w (bpg_pos w) cut) hy
  obtain ⟨j,_,sy⟩ := cd_mul w hs hy
  obtain ⟨l,_,ty⟩ := cd_mul w ht hy
  obtain ⟨m,_,db⟩ := cd_mul w hd hb
  obtain ⟨n,_,tb⟩ := cd_mul w ht hb
  have sm := within_trans w (be_mono w hy (cap nt) (aq_comm w sy (cd_axis w hy))
    (aq_comm w ty (cd_axis w hy))) (be_mono w ht yb ty tb)
  exact within_trans w (be_mono w hy ⟨r,hr,xr⟩ (aq_comm w xy (cd_axis w hy))
    (aq_comm w py (cd_axis w hy))) (bds_harmonic_add w (save a q y i b m ha na cut size qy ca db)
      sm (ad_right w (an_group w) qs qy sy py) (ad_right w (an_group w) dt db tb kb))

#print axioms bpf_restore
#print axioms bpf_linear
#print axioms bpf_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
