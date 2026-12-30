import BYhLater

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

variable {E₀ : Prop}

/-- An arbitrary fixed multiplier witnessing growth can be replaced
    by a single sign. The extra square allows even multiplier zero. -/
theorem byh_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (ha : rc_count Q e o a) (az : am_mul Q e o a p z)
    (hp : Whole Q e o p)
    (rise : BYfRise Q e o H z E₀) : BYfRise Q e o H p E₀ := by
  intro k hk
  obtain ⟨l,hl,ak⟩ := cd_mul w ha hk
  obtain ⟨q,lq⟩ := (an_group w).reversible.toProbeSum.total l e
  rcases rise q (rc_succ hl lq) with done|⟨d,hd,nd,all⟩
  · exact .inl done
  refine .inr ⟨d,hd,nd,?_⟩
  intro n u y s t hn dn total pu nn kt
  have nz : ¬ SameRow Q n o := by
    obtain ⟨r,hr,dr⟩ := dn
    exact fun no => nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl no).mp dr)).1
  have hs := count_mul w hn hn nn
  have hy := whole_mul w hp (bo_signed w (bo_sum_data w data) total) pu
  rcases bds_bound w hy (count_mul w hk hs kt) with ⟨r,hr,_,tr⟩|yt
  · exact .inr ⟨r,hr,tr⟩
  obtain ⟨v,zu,_⟩ := am_total w (am_star_axis w (whole_real w (whole_mul w (.inl ha) hp az))) u
  obtain ⟨x,_,ls⟩ := cd_mul w hl hs
  obtain ⟨r,_,qs⟩ := cd_mul w (rc_succ hl lq) hs
  rcases all n u v s r hn dn total zu nn qs with done|rv
  · exact .inl done
  have vx := be_mono w ha yt (bhc_assoc w az pu zu) (bhc_assoc w ak kt ls)
  exact (read_no_back w (show Smaller Q e o x r from
    ⟨s,hs,aq_live w nn nz nz,ad_right w (an_group w) lq ls am_one_left qs⟩)
    (within_trans w rv vx)).elim

/-- Pick one of the two signs before specifying the higher depth,
    its row, the requested growth factor or the late endpoint. -/
theorem byh_orient (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hb : rc_count Q e o b) :
    ∃ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) ∧
      ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
        BYfRise Q e o H p (BYhHit Q e o G m b) := by
  obtain ⟨z,hz,all⟩ := byh_all w hA hB mask nh path hm nm hb
  have src := (bu_reading w hA hB mask).1
  rcases hz with hz|⟨a,ha,az⟩
  · refine ⟨e,.inl am_refl,?_⟩
    intro j H ij other
    exact byh_unit w (bo_layer w src other).2 hz (am_one_right w (cd_axis w hz))
      (.inl (count_one w)) (all j H ij other)
  obtain ⟨p,ep⟩ := (an_group w).reversible.onto e o
  obtain ⟨r,ap,_⟩ := am_total w (cd_axis w ha) p
  have ar := ag_distrib w ep (am_one_right w (cd_axis w ha)) ap (am_zero_right w (cd_axis w ha))
  have mul := am_move w ap am_refl am_refl (an_unique w ar az)
  refine ⟨p,.inr (an_swap w ep),?_⟩
  intro j H ij other
  exact byh_unit w (bo_layer w src other).2 ha mul
    (.inr ⟨e,count_one w,ep⟩) (all j H ij other)

#print axioms byh_unit
#print axioms byh_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
