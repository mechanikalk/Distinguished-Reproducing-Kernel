import BYwRed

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

/-- At every layer the readings on the omitted two-column are at
    most a fixed multiple of the index. A divisor pass doubles that
    multiple because the next index is twice the preceding one. -/
theorem byw_lift_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e b) (hb : CountPrime Q e o b) (cut : CountDvd Q e o b h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ m, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      ∀ j v r t, rpow_at Q e o b j v → G v r → am_mul Q e o m v t → Within Q e o r t := by
  have src := bu_reading w hA hB mask
  have first : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := count_one w
  have ne := am_one_live w
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧
    ∃ m, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      ∀ j v r t, rpow_at Q e o b j v → H v r → am_mul Q e o m v t → Within Q e o r t)
      ?_ ?_).2.2
  · intro _ _
    refine ⟨src.1,first,e,one,ne,?_⟩
    intro j v r t bv vr ev
    have vt := am_congr w am_one_left ev am_refl am_refl
    rcases rpow_cases bv with ⟨_,ve⟩|⟨_,a,ba,_,av⟩
    · have er := src.1.2.2 e v e r one ne (am_rev ve) first vr
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_trans (am_rev er) (am_trans (am_rev ve) vt))⟩
    have ro := (src.2.1 b hb).2 cut v r ⟨a,bmo_count w hb.1 ba,av⟩ vr
    exact ⟨t,count_mul w one (count_mul w hb.1 (bmo_count w hb.1 ba) av) ev,
      an_swap w ((rc_add_zero w ro).mpr am_refl)⟩
  rintro _ _ F ⟨data,unit,m,hm,nm,prev⟩ _
  have out := bo_repeat_data w data
  have start : BODiv Q e o F e e := bo_initial w (cd_self w one) unit
  obtain ⟨d,hd,mb⟩ := cd_mul w hm hb.1
  have nd := aq_live w mb nm hb.2.1
  have mm := (ri_double w two).mp (aq_comm w mb (cd_axis w hb.1))
  refine ⟨out,start,d,hd,nd,?_⟩
  intro j v r t bv
  refine rpow_induct bv (fun _ a => ∀ x y, BODiv Q e o F a x → am_mul Q e o d a y →
    Within Q e o x y) ?_ ?_ r t
  · intro _ a _ ae x y ax dy
    have ex := out.2.2 e a e x one ne (am_rev ae) start ax
    have yd := am_congr w dy (am_one_right w (cd_axis w hd)) am_refl ae
    obtain ⟨z,hz,ez⟩ := be_pos w hd nd
    exact ⟨z,hz,(ag_rows w ex am_refl (am_rev yd)).mp ez⟩
  intro _ k a v' ba ih ik av x y vx dy
  obtain ⟨l,al⟩ := out.1 a (bmo_count w hb.1 ba) (bmo_live w hb.2.1 ba)
  have now := rpow_succ ba ik av
  have hv := bmo_count w hb.1 now
  obtain ⟨z,vz⟩ := data.1 v' hv (bmo_live w hb.2.1 now)
  obtain ⟨s,_,mv⟩ := cd_mul w hm hv
  exact bds_harmonic_add w (ih l s al (am_compose w mb av mv)) (prev k v' z s now vz mv)
    (bv_power w data hb ba av al vz vx) (ad_right w (an_group w) mm mv mv dy)

#print axioms byw_lift_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
