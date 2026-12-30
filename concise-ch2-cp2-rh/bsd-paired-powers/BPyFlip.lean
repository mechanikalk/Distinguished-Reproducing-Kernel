import BPyFloor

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

/-- Apply the paired comparison to the entire p part of each input.
    The shared cofactor can have either sign, or can vanish. -/
theorem bpy_flip (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p) :
    BClFlip Q e o G d := by
  intro m n x y hm nm dm mx ny
  have out := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  obtain ⟨k,a,j,pow,hj,pj,aj⟩ : ∃ k a j, rpow_at Q e o p k a ∧
      rc_count Q e o j ∧ ¬ CountDvd Q e o p j ∧ am_mul Q e o a j m := by
    rcases cd_decide w hp.1 hm with hit|miss
    · obtain ⟨k,a,j,_,_,pow,hj,pj,aj⟩ := bx_block_exists w hm nm hp hit
      exact ⟨k,a,j,pow,hj,pj,aj⟩
    exact ⟨o,e,m,rpow_zero (cd_axis w hp.1),hm,miss,am_one_left⟩
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨b,_,rb,_⟩ := rpow_total w (cd_axis w hr.1) (rpow_count pow)
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hr rb r).1 am_refl)
  obtain ⟨t,ht,lb⟩ := cd_mul w (count_mul w hr.1 hr.1 rr) hb
  have nt := aq_live w lb (aq_live w rr hr.2.1 hr.2.1) nb
  obtain ⟨u,hu,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨c,hc,pu⟩ := cd_mul w hp.1 hu
  have nc := aq_live w pu hp.2.1 (aq_live w pa hp.2.1 na)
  have da := am_compose w pp pa pu
  obtain ⟨x',ax⟩ := out.1 a ha na
  obtain ⟨y',cy⟩ := out.1 c hc nc
  obtain ⟨z,bz⟩ := out.1 b hb nb
  obtain ⟨s,ts⟩ := out.1 t ht nt
  have start := bpy_floor w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap pow rb ax bz
  have flip := (bpy_turn w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap
    pow rb da lb ax bz cy ts start).2.1
  obtain ⟨v,kv⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨g,vg⟩ := (an_group w).reversible.toProbeSum.total v e
  have later := rpow_succ (rpow_succ pow kv pa) vg pu
  obtain ⟨b₁,jb⟩ := out.1 j hj nj
  exact bcl_dilate w (out.2.1 j b₁ hj nj jb)
    (fac p k a j m x' b₁ x hp pow hj pj aj ax jb mx)
    (fac p g c j n y' b₁ y hp later hj pj (am_compose w da aj dm) cy jb ny) flip

#print axioms bpy_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
