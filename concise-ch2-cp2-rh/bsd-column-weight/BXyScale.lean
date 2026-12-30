import BXyPeriod
import BXyZero
import BMcReady
import BMcCover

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

/-- Fix the exclusion and clearing factor before choosing the
    amplification. Either the zero columns already pay a half
    unit, or a period with only nonzero columns supplies the
    stronger estimate on the magnitude of this same cut. -/
theorem bxy_scale (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (two : IntrinsicSum Q e e p) :
    ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧ ∀ a, rc_count Q e o a →
      BWsHit Q e o (BSpRough Q e o g (BUCoeff Q e o A B h)) p ∨
      ∃ y, rc_count Q e o y ∧ ¬ SameRow Q y o ∧
        BMcCover Q e o y v a (BSmSize Q e o (BSpRough Q e o g (BUCoeff Q e o A B h))) := by
  have data := (bu_reading w hA hB mask).1
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  obtain ⟨b,hb,nb,ready⟩ := bmc_ready w hA hB mask nh path
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨r,hr,gh⟩ := cd_mul w hg hh
  obtain ⟨s,hs,br⟩ := cd_mul w hb hr
  have ns := aq_live w br nb (aq_live w gh ng nh)
  have rs : CountDvd Q e o r s := ⟨b,hb,aq_comm w br (cd_axis w hr)⟩
  have gs := cd_trans w (show CountDvd Q e o g r from ⟨h,hh,gh⟩) rs
  have hx := cd_trans w (show CountDvd Q e o h r from ⟨g,hg,aq_comm w gh (cd_axis w hh)⟩) rs
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,su⟩ := plus s e
  obtain ⟨v,uu⟩ := plus u u
  have hu := rc_succ hs su
  have nu := roc_live w hs su
  refine ⟨v,count_add w hu hu uu,aq_live w ((ri_double w two).mpr uu) (ri_two_live w two) nu,?_⟩
  intro a ha
  obtain ⟨c,hc,aa⟩ := cd_mul w ha ha
  have hp := rc_succ (count_one w) two
  obtain ⟨k,cp⟩ := plus c p
  obtain ⟨t,m,z,ht,nt,hm,nm,scan,km,zt,clean,alt⟩ :=
    bxy_period w data hs ns (count_add w hc hp cp)
  rcases alt with live|zero
  · obtain ⟨y,hy,tu⟩ := cd_mul w ht hu
    obtain ⟨l,_,cm⟩ := cd_mul w hc hm
    have lt := within_trans w (be_mono w hm ⟨p,hp,cp⟩
      (aq_comm w cm (cd_axis w hm)) (aq_comm w km (cd_axis w hm))) zt
    have at' := ready s hs ns ⟨r,hr,br⟩ t m ht nt clean live scan
    refine .inr ⟨y,hy,aq_live w tu nt nu,bmc_cover w data (bsp_rough_data w data hg ng)
      ?_ hs ns ht nt hm nm ha aa cm lt at' su uu tu⟩
    intro n x avoid hit
    exact .inr ⟨fun P' hP pn pg => avoid P' hP pn (cd_trans w pg gs),hit⟩
  obtain ⟨l,_,pm⟩ := cd_mul w hp hm
  have lt := within_trans w (be_mono w hm ⟨c,hc,an_swap w cp⟩
    (aq_comm w pm (cd_axis w hm)) (aq_comm w km (cd_axis w hm))) zt
  exact .inl (bxy_zero w hA hB mask hg ng ht nt
    (fun P' hP pt pg => clean P' hP pt (cd_trans w pg gs))
    (fun P' hP pt ph => clean P' hP pt (cd_trans w ph hx)) zero scan two pm lt)

#print axioms bxy_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
