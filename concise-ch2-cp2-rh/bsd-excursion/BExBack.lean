import BExForce
import BExSeek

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

/-- One-sided comparisons descend a full divisor pass. If the
    requested comparison was missed in the finite search, the mass
    found by that search forces a strictly positive later reading. -/
theorem bex_back (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (recur : BExRecur Q e o (BODiv Q e o G)) :
    BExRecur Q e o G := by
  intro j c hj hc
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  rcases bex_seek w data hj hc two four with hit|⟨r,l,v,x,y,z,hr,cr,hl,nl,mass,jv,fl,xy,low⟩
  · exact hit
  have small := bex_follow w data recur hr hl nl mass hj jv two four fl xy low
  obtain ⟨n,u,t,_,_,_,hn,nn,rn,read,ju,ht,_⟩ :=
    small o e e e o o (rc_null am_refl) (zero e).1 (zero e).1
      (brv_unit w (count_one w)) (rc_null am_refl) am_one_left ⟨r,hr,(zero r).1⟩
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨a,ts⟩ := plus t s
  exact ⟨n,u,t,s,a,hn,nn,bh_then w cr rn,read,ju,sq,ts,a,count_add w ht hs ts,(zero a).1⟩

theorem bex_recur (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G) :
    BExRecur Q e o G := by
  intro j c hj hc
  have grp := an_group w
  obtain ⟨b,hb,late⟩ := bex_signed w hj thin
  obtain ⟨i,hi,after⟩ := bb_middle_after w hb hc
  obtain ⟨n,step⟩ := grp.reversible.toProbeSum.total i e
  have hn := rc_succ hi step
  have nn := roc_live w hi step
  obtain ⟨bi,ci,_⟩ := after i (bo_inside w)
  obtain ⟨u,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨t,ju,_⟩ := am_total w (am_star_axis w (whole_real w hj)) u
  obtain ⟨s,_,sq⟩ := cd_mul w hn hn
  obtain ⟨z,ts⟩ := grp.reversible.toProbeSum.total t s
  obtain ⟨a,ta⟩ := grp.reversible.onto t o
  have box := late n u t s hn nn (within_trans w bi ⟨e,count_one w,step⟩) total ju sq
  exact ⟨n,u,t,s,z,hn,nn,bh_then w ci ⟨e,count_one w,am_one_live w,step⟩,total,ju,sq,ts,
    bds_harmonic_add w (bo_inside w) (bk_upper w (be_neg w ta box)) ta ts⟩

/-- Any successful depth supplies arbitrarily late one-sided square
    comparisons on the starting row. No growth bound at an intermediate
    depth is assumed. -/
theorem bex_descend (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fade : BOFades Q e o G i) : BExRecur Q e o G := by
  obtain ⟨H,path,thin⟩ := fade
  have both := path (fun _ F => BOData Q e o F ∧ (BExRecur Q e o F → BExRecur Q e o G))
    (fun _ _ => ⟨data,fun recur => recur⟩)
    (fun _ _ _ ih _ => ⟨bo_repeat_data w ih.1,fun recur => ih.2 (bex_back w ih.1 recur)⟩)
  exact both.2 (bex_recur w both.1 thin)

/-- A positive successful depth leaves the first pass available for
    descent. In particular the alternation estimate applies even
    when no intermediate depth is known to pass. -/
theorem bex_later (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ni : ¬ SameRow Q i o) (fade : BOFades Q e o G i) :
    BExRecur Q e o (BODiv Q e o G) := by
  obtain ⟨H,path,thin⟩ := fade
  refine bo_last path (fun i F => ¬ SameRow Q i o → BOThin Q e o F →
    BExRecur Q e o (BODiv Q e o G)) (fun _ io ni _ => (ni io).elim) ?_ ni thin
  intro a b F prev _ _ ok
  have pass := prev (fun k S => BORepeat Q e o (BODiv Q e o G) k (BODiv Q e o S))
    (fun _ zo => bo_begin zo) (fun _ _ _ h step => bo_more h step)
  exact bex_descend w (bo_repeat_data w data) (i := a) ⟨_,pass,ok⟩

#print axioms bex_back
#print axioms bex_recur
#print axioms bex_descend
#print axioms bex_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
