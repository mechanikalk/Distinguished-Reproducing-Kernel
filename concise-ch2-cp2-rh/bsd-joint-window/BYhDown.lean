import BYhSample
import BYfSmall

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

/-- Fading at this layer or any later one forces both bounds
    throughout arbitrarily late intervals of any prescribed length. -/
theorem byh_down (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : Within Q e o i j) (fade : BOFades Q e o (BUCoeff Q e o A B h) j) :
    BYhWindow Q e o G := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨r,hr,ir⟩ := ij
  rcases hs_row_cases w r o with eq|nr
  · have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
      fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl
    have thin := (bo_replace w src src same path (am_rev ((rc_add_zero w eq).mp ir))).mp fade
    refine byh_window w hA hB mask nh path ?_
    intro m b hm nm hb
    obtain ⟨a,ha,late⟩ := thin m hm nm
    obtain ⟨l,hl,both⟩ := bb_middle_after w hb ha
    obtain ⟨n,u,v,x,hn,nz,ln,total,cost,mx,small⟩ :=
      byf_small w hA hB mask nh path ⟨r,hr,ir⟩ fade hm hl
    obtain ⟨bn,an',_⟩ := both n ln
    obtain ⟨s,_,nn⟩ := cd_mul w hn hn
    exact ⟨n,u,v,s,x,hn,nz,bn,total,cost,nn,mx,small,late n u x s hn nz an' total mx nn⟩
  obtain ⟨H,other,thin⟩ := fade
  exact byh_sample w hA hB mask nh path ⟨r,hr,nr,ir⟩ other (count_one w)
    (byh_bound w (bo_layer w src other).2 thin)

#print axioms byh_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
