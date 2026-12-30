import BExSearch
import BExEarly
import BExHarmonic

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

/-- Either find a lower square comparison beyond c or a cut at
    least c with signed mass at most minus four. The finite search
    ends once the harmonic sum covers the initial cost plus 24. -/
theorem bex_seek (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : Whole Q e o j) (hc : rc_count Q e o c) (two : IntrinsicSum Q e e p)
    (four : IntrinsicSum Q p p q) :
    BExAbove Q e o G j c ∨ ∃ r l v x y z, rc_count Q e o r ∧ Within Q e o c r ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BOScan Q e o (BCnPart Q e o G l) o r v ∧
      am_mul Q e o j v x ∧ am_mul Q e o q l y ∧ IntrinsicSum Q x y z ∧ Within Q e o z o := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨a,six⟩ := plus q p
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have ha := count_add w hq hp six
  have na := (ro_rise w (roc_nonnegative w hq)
    ⟨roc_nonnegative w hp,ri_two_live w two⟩ six).2
  obtain ⟨B,hB,early⟩ := bex_initial w data hj hc ha
  obtain ⟨m,hm,mc⟩ := cd_mul w hc hB
  obtain ⟨b,hb,aq⟩ := cd_mul w ha hq
  obtain ⟨k,mb⟩ := plus m b
  obtain ⟨r,l,F,s,u,hr,cr,hl,nl,cov,rows,rule,scan,kl,us⟩ :=
    bex_harmonic w (count_add w hm hb mb) hc
  obtain ⟨v,mass⟩ := bcn_mass_read w data hr cov
  obtain ⟨x,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  obtain ⟨A,ax,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨T,sA⟩ := plus s A
  obtain ⟨E,hE,Bl⟩ := cd_mul w hB hl
  rcases bex_search w data hj hc two four six hE
      (fun i y t b x z hi ni ic hy iy part jt ab yc =>
        early l i y t b x z E hl hi ni ic hy iy part jt ab yc Bl)
      rows rule mass scan jv ax sA with hit|⟨i,t,_,_,ic,iE,Tt⟩
  · exact .inl hit
  obtain ⟨y,hy,ql⟩ := cd_mul w hq hl
  obtain ⟨z,xy⟩ := plus x y
  refine .inr ⟨r,l,v,x,y,z,hr,cr,hl,nl,mass,jv,ql,xy,?_⟩
  obtain ⟨M,_,cE⟩ := cd_mul w hc hE
  obtain ⟨W,_,ay⟩ := cd_mul w ha hy
  obtain ⟨V,az,_⟩ := am_total w (cd_axis w ha) z
  obtain ⟨U,uA⟩ := plus u A
  have MW := ad_right w grp mb (am_compose w mc Bl cE) (am_compose w aq ql ay) kl
  have MV := az_rotate w MW (ag_distrib w (an_swap w xy) ay ax az) uA
  have tM := be_mono w hE ic (aq_comm w iE (cd_axis w hE)) (aq_comm w cE (cd_axis w hE))
  have UM := within_trans w (bds_harmonic_add w us (bo_inside w) uA sA) (within_trans w Tt tM)
  have Vo := bmo_loss_cancel w (an_swap w MV) (grp.reversible.toProbeSum.zero (ra_origin w) M).1 UM
  rcases whole_add w (whole_mul w hj (bcn_whole w data mass) jv) (.inl hy) xy with hz|⟨D,hD,Dz⟩
  · exact be_order w ha na hz (rc_null am_refl) az (am_zero_right w (cd_axis w ha)) Vo
  exact ⟨D,hD,an_swap w Dz⟩

#print axioms bex_seek
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
