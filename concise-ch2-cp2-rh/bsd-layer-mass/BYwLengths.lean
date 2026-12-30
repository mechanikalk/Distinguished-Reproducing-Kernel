import BYwAverage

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

/-- Choose the cutoff before the spacing. With J = 24(k+1), let
    b = 48sJ and c = (48J)b³. Then s(cj⁴) = (bj)⁴ and bj covers
    both 48s and J for every positive j. -/
theorem byw_lengths (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ) :
    ∃ J, rc_count Q e o J ∧ ¬ SameRow Q J o ∧
      ∀ s, rc_count Q e o s → ¬ SameRow Q s o →
        ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧
          ∀ j a v n u l z x y, rc_count Q e o j → ¬ SameRow Q j o →
            am_mul Q e o j j a → am_mul Q e o a a v → am_mul Q e o c v n →
            am_mul Q e o s n u → rc_count Q e o l →
            BOScan Q e o (BYwLine Q e o J k l u s) o n z →
            am_mul Q e o l n x → am_mul Q e o φ z y → Within Q e o y x := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨α,ke⟩ := plus k e
  have hα := rc_succ hk ke
  have hδ := rc_succ (count_one w) two
  have nδ := ri_two_live w two
  obtain ⟨t,three⟩ := plus δ e
  obtain ⟨g,hg,eight⟩ := cd_mul w hδ (count_mul w hδ hδ four)
  obtain ⟨h,hh,twenty⟩ := cd_mul w hg (rc_succ hδ three)
  obtain ⟨p,hp,forty⟩ := cd_mul w hh hδ
  have nh := aq_live w twenty (aq_live w eight nδ (aq_live w four nδ nδ)) (roc_live w hδ three)
  have np := aq_live w forty nh nδ
  obtain ⟨J,hJ,hαJ⟩ := cd_mul w hh hα
  have nJ := aq_live w hαJ nh (roc_live w hk ke)
  have kJ := within_trans w (show Within Q e o k α from ⟨e,count_one w,ke⟩)
    (bmo_mul w (count_one w) hα (be_pos w hh nh) (bo_inside w) am_one_left hαJ)
  refine ⟨J,hJ,nJ,?_⟩
  intro s hs ns
  obtain ⟨q,hq,ps⟩ := cd_mul w hp hs
  obtain ⟨m,hm,pJ⟩ := cd_mul w hp hJ
  obtain ⟨b,hb,sm⟩ := cd_mul w hs hm
  have qJ := am_compose w (aq_comm w ps (cd_axis w hs)) pJ sm
  have Jb := bmo_mul w (count_one w) hJ (be_pos w hq (aq_live w ps np ns))
    (bo_inside w) am_one_left qJ
  have qb := be_mono w hq (be_pos w hJ nJ) (am_one_right w (cd_axis w hq)) qJ
  have nm := aq_live w pJ np nJ
  have nb := aq_live w sm ns nm
  obtain ⟨ρ,hρ,mb⟩ := cd_mul w hm hb
  obtain ⟨μ,hμ,bb⟩ := cd_mul w hb hb
  obtain ⟨c,hc,ρμ⟩ := cd_mul w hρ hμ
  obtain ⟨τ,_,μμ⟩ := cd_mul w hμ hμ
  have sc := bhc_assoc w (bhc_assoc w sm mb bb) ρμ μμ
  refine ⟨c,hc,aq_live w ρμ (aq_live w mb nm nb) (aq_live w bb nb nb),?_⟩
  intro j a v n u l z x y hj nj jj aa cv sn hl read lN my
  have ha := count_mul w hj hj jj
  have hn := count_mul w hc (count_mul w ha ha aa) cv
  obtain ⟨d,hd,bj⟩ := cd_mul w hb hj
  obtain ⟨r,hr,μa⟩ := cd_mul w hμ ha
  have dd := rr_square_product w bb jj bj μa
  have rr := rr_square_product w μμ aa μa (am_compose w sc cv sn)
  have bd := be_mono w hb (be_pos w hj nj) (am_one_right w (cd_axis w hb)) bj
  have dr := be_mono w hd (be_pos w hd (aq_live w bj nb nj)) (am_one_right w (cd_axis w hd)) dd
  have Jd := within_trans w Jb bd
  exact byw_average w hJ hk hl hs ns hn hr hd sn rr dd ke two three four eight twenty forty
    ⟨J,hαJ,bo_inside w⟩ nJ (within_trans w kJ Jd) ⟨q,ps,within_trans w qb bd⟩
    (within_trans w Jd dr) read lN my

#print axioms byw_lengths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
