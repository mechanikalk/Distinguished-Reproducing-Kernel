import BPfFew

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

/-- Multiply the desired estimate mY ≤ n by kn. The lower
    incidence estimate gives kmn ≤ S. The upper estimate gives
    SY ≤ kn². Both use precisely the same endpoint. -/
theorem bpf_flat (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hr : rc_count Q e o r) (many : BVOutside Q e o C) :
    BSzFlat Q e o (BPfFew Q e o C r) := by
  obtain ⟨t,ht,nt,pass⟩ := many
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,rt⟩ := plus r t
  obtain ⟨j,dj⟩ := plus d e
  obtain ⟨k,jj⟩ := plus j j
  have hd := count_add w hr ht rt
  have hj := rc_succ hd dj
  have hk := count_add w hj hj jj
  have nk := fun ko => roc_live w hd dj (ro_proper w (roc_nonnegative w hj)
    (roc_nonnegative w hj) ((ag_rows w am_refl am_refl ko).mp jj)).1
  intro m hm
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨a,ha,km⟩ := cd_mul w hk hm
  obtain ⟨b,hb,pa⟩ := cd_mul w hp ha
  obtain ⟨l,hl,late⟩ := bpg_prefix w hb h hh nh
  refine ⟨l,hl,?_⟩
  intro n y v hn ln scan my
  rcases hs_row_cases w n o with no|nn
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans ((am_zero w my).mpr (.inr (bk_empty w no scan))) (am_rev no))⟩
  have hy := bsz_div_scan w (fun _ _ _ _ hit => (bpf_pos w hit).1) scan
  obtain ⟨s,full⟩ := bo_exists w (bo_repeat_data w (bpg_unit w hh)) (rc_null am_refl) hn
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  obtain ⟨g,hg,an'⟩ := cd_mul w ha hn
  obtain ⟨u,_,bn⟩ := cd_mul w hb hn
  obtain ⟨z,ss⟩ := plus s s
  have gs := be_order w hp (ri_two_live w two) hg hs (bhc_assoc w pa an' bn)
    ((ri_double w two).mpr ss) (late n s u z hn ln full bn ss)
  obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
  obtain ⟨c,_,kq⟩ := cd_mul w hk hq
  obtain ⟨f',_,sy⟩ := cd_mul w hs hy
  have fc := bpf_few w hh hr ht nt pass rt dj jj hn full scan sq kq sy
  obtain ⟨i,hi,kn⟩ := cd_mul w hk hn
  obtain ⟨x,_,gy⟩ := cd_mul w hg hy
  obtain ⟨l',_,mn⟩ := cd_mul w hm hn
  have im := am_compose w kn (aq_comm w mn (cd_axis w hn)) (bhc_assoc w km mn an')
  exact be_order w hi (aq_live w kn nk nn) (count_mul w hm hy my) hn
    (bhc_assoc w im my gy) (am_compose w kn sq kq)
    (within_trans w (be_mono w hy gs (aq_comm w gy (cd_axis w hy))
      (aq_comm w sy (cd_axis w hy))) fc)

#print axioms bpf_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
