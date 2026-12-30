import BYfAll
import BYcDirect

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

/-- Fading at any depth at least i forces arbitrarily late
    cancellation against the running total of magnitudes at i. -/
theorem byf_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : Within Q e o i j) (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) : BYbSmall Q e o G m b := by
  have src := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl
  obtain ⟨r,hr,ir⟩ := ij
  have he := count_one w
  have ne := am_one_live w
  rcases hs_row_cases w r o with eq|nr
  · have thin := (bo_replace w src src same path (am_rev ((rc_add_zero w eq).mp ir))).mp fade
    exact (byc_core w A B h hA hB mask nh i G path m e b hm he hb).2
      ((be_after w).mp thin e he ne)
  obtain ⟨H,other,thin⟩ := fade
  have out := (bo_layer w src other).2
  obtain ⟨a,ha,late⟩ := thin e he ne
  refine byf_sample w hA hB mask nh path hm hb ?_
  intro z sign
  have zm : Box Q e o z m := by
    rcases sign with eq|neg
    · exact ⟨m,hm,bo_inside w,.inl eq⟩
    exact ⟨m,hm,bo_inside w,.inr (an_swap w neg)⟩
  refine ⟨j,H,m,⟨r,hr,nr,ir⟩,other,hm,?_⟩
  intro d hd
  obtain ⟨q,aq⟩ := (an_group w).reversible.toProbeSum.total a d
  obtain ⟨n,qn⟩ := (an_group w).reversible.toProbeSum.total q e
  have hq := count_add w ha hd aq
  have hn := rc_succ hq qn
  have nz := roc_live w hq qn
  have an' := within_trans w ⟨d,hd,aq⟩ ⟨e,he,qn⟩
  obtain ⟨u,total⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  obtain ⟨y,zu,_⟩ := am_total w (bx_box_axis w zm) u
  obtain ⟨s,hs,nn⟩ := cd_mul w hn hn
  obtain ⟨t,_,ms⟩ := cd_mul w hm hs
  exact ⟨n,u,y,s,t,hn,nz,within_trans w ⟨a,ha,an_swap w aq⟩ ⟨e,he,qn⟩,total,zu,nn,ms,
    bk_upper w (bq_box_mul w zm (late n u u s hn nz an' total am_one_left nn) zu ms)⟩

#print axioms byf_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
