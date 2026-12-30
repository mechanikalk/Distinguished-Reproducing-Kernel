import BOpPick
import BOpShrink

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

/-- The coefficient is a nonzero whole reading. An extra factor r+1
    in its bound puts the chosen spacing strictly past r. -/
theorem bop_far (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rb : IntrinsicSum Q r e b)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (bl : am_mul Q e o b l p)
    (hd : rc_count Q e o d) (ha : Whole Q e o a) (na : ¬ SameRow Q a o)
    (small : ∀ z, am_mul Q e o p a z → Box Q e o z d) :
    Smaller Q e o r d ∧ ∀ z, am_mul Q e o l a z → Box Q e o z d := by
  have hb := rc_succ hr rb
  have nb := roc_live w hr rb
  have hp := count_mul w hb hl bl
  obtain ⟨x,pa,_⟩ := am_total w (cd_axis w hp) a
  have pd : Within Q e o p d := by
    rcases ha with ha|⟨c,hc,ca⟩
    · exact within_trans w (be_mono w hp (be_pos w ha na)
        (am_one_right w (cd_axis w hp)) pa) (bk_upper w (small x pa))
    have nc : ¬ SameRow Q c o := fun co => na ((rc_add_zero w co).mp (an_swap w ca))
    obtain ⟨y,_,pc⟩ := cd_mul w hp hc
    have xy := ag_distrib w (an_swap w ca) pa pc (am_zero_right w (cd_axis w hp))
    exact within_trans w (be_mono w hp (be_pos w hc nc)
      (am_one_right w (cd_axis w hp)) pc) (bk_upper w (be_neg w xy (small x pa)))
  constructor
  · obtain ⟨v,hv,bv⟩ := within_trans w
      (be_mono w hb (be_pos w hl nl) (am_one_right w (cd_axis w hb)) bl) pd
    obtain ⟨u,ve⟩ := (an_group w).reversible.toProbeSum.total v e
    exact ⟨u,rc_succ hv ve,roc_live w hv ve,
      an_swap w (defect_assoc w ve (an_swap w rb) (an_swap w bv))⟩
  intro z la
  obtain ⟨s,_,bd⟩ := cd_mul w hb hd
  have ds := be_mono w hd (be_pos w hb nb) (am_one_right w (cd_axis w hd))
    (aq_comm w bd (cd_axis w hd))
  exact be_drop w hb nb hd (whole_mul w (.inl hl) ha la)
    (bhc_assoc w bl la pa) bd (be_extent w ds (small x pa))

/-- One scan supplies all the new prime factors. The same nonzero
    d avoids the prescribed support and pays the prescribed scale. -/
theorem bop_choose (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (rule : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∃ b y z r u v, BSlFirst Q e o G p b y ∧ rc_count Q e o z ∧ Box Q e o y z ∧
        rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ am_mul Q e o p z u ∧
        am_mul Q e o b r v ∧ Within Q e o u v)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hr : rc_count Q e o r) :
    ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d a ∧ ¬ SameRow Q a o ∧
      BSpAvoid Q e o h d ∧ Smaller Q e o r d ∧
      ∀ z, am_mul Q e o l a z → Box Q e o z d := by
  obtain ⟨b,rb⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨p,hp,bl⟩ := cd_mul w (rc_succ hr rb) hl
  obtain ⟨k,hk,ph⟩ := cd_mul w hp hh
  obtain ⟨c,hc,save⟩ := bds_density w hk
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hc
  obtain ⟨n,hn,th⟩ := cd_mul w ht hh
  have nn := aq_live w th nt nh
  obtain ⟨u,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hn nn) (rc_null am_refl) hn
  have hu := (bds_mono w hn nn hn hn (bo_inside w) scan scan).1
  obtain ⟨v,_,ku⟩ := cd_mul w hk hu
  have bound := save n u v hn nn
    (fun i hi ni le => cd_trans w (cover i hi ni le) ⟨h,hh,th⟩) scan ku
  obtain ⟨d,a,hd,nd,da,na,clean,_,hit⟩ := bop_pick w data one fac hh nh rule ht nt n u th scan
  have ha := data.2.1 d a hd nd da
  refine ⟨d,a,hd,nd,da,na,clean,bop_far w hr rb hl nl bl hd ha na ?_⟩
  exact fun _ la => bop_shrink w ht nt hh nh hp hd hu ha th ph ku bound hit la

#print axioms bop_far
#print axioms bop_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
