import BYfRun
import BYcAlternative
import BYbRound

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

/-- Fix the sign before asking about heights. A single large
    absolute mass persists, even when the signed scan changes.
    In that case the sign theorem supplies the small reading. -/
theorem byf_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ z, (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      BYfRun Q e o G z (BYbSmall Q e o G m b) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨j,z,hj,_,bj,sign,dom⟩ := byb_sign w hA hB mask nh path hm hb
  refine ⟨z,sign,?_⟩
  intro k hk
  rcases byc_alternative w hA hB mask nh path hm hk hj with
    ⟨r,s,v,u,hr,nr,jr,total,cost,ms,box⟩|⟨a,x,t,g,ha,na,ja,total,aa,kt,bad⟩
  · exact .inl ⟨r,s,v,u,hr,nr,within_trans w bj jr,total,cost,ms,box⟩
  have mag := bo_sum_data w (bmag_size_data w data)
  obtain ⟨l,first⟩ := bo_exists w mag (rc_null am_refl) ha
  have he := count_one w
  have ne := am_one_live w
  have rough := bsp_rough_data w data he ne
  obtain ⟨v,raw⟩ := bo_exists w (bo_sum_data w rough) (rc_null am_refl) ha
  have vx := (bo_total_iff w rough data).mpr (bsp_rough_unit w data) a v x ha na raw total
  have xl := bo_box w vx (byb_rough_box w data he ne raw first)
  have gl : Within Q e o g l := by
    rcases rc_distance w (count_mul w hk (count_mul w ha ha aa) kt) (byb_sign_count w first)
      with ⟨d,hd,gd|ld⟩
    · exact ⟨d,hd,gd⟩
    exact (bad (be_extent w ⟨d,hd,ld⟩ xl)).elim
  refine .inr ⟨a,t,g,ha,na,aa,kt,?_⟩
  intro n u y hn an' read zu
  obtain ⟨v,cost⟩ := bo_exists w mag (rc_null am_refl) hn
  rcases dom n u v y hn (within_trans w ja an') read cost zu with ⟨d,hd,_,vd⟩|small
  · exact .inr (within_trans w gl (within_trans w (byb_mono w data ha hn an' first cost)
      ⟨d,hd,vd⟩))
  exact .inl small

#print axioms byf_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
