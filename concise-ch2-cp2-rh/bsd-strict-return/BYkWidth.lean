import BOrRange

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

/-- For a fixed nonwhole ordinate the same positive multiplier works
    at every retained prime, independently of the abscissa. -/
theorem byk_width (w : rw_marked Q e o f M D P)
    (hy : ZRational Q e o y) (ny : ¬ Whole Q e o y) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BVOutside Q e o (fun p =>
      ∀ x t s u, BVCell Q e o p x y t → am_mul Q e o p p s →
        am_mul Q e o k t u → Within Q e o s u) := by
  obtain ⟨d,b,hd,nd,hb,dy⟩ := hy
  have grp := an_group w
  obtain ⟨k,dd⟩ := grp.reversible.toProbeSum.total d d
  have hk := count_add w hd hd dd
  have nk := (ro_rise w (roc_nonnegative w hd) ⟨roc_nonnegative w hd,nd⟩ dd).2
  refine ⟨k,hk,nk,bv_map (bor_proportion w hd nd hb dy ny) ?_⟩
  rintro p hp bound x t s u ⟨a,c,⟨l,le,hc,ha,_,r,pc,ra⟩,_,_,_,yc⟩ pp kt
  obtain ⟨v,_,dc⟩ := cd_mul w hd hc
  obtain ⟨j,_,kc⟩ := cd_mul w hk hc
  have pj := bound c v j hc yc dc (ad_right w grp dd dc dc kc)
  obtain ⟨z,_,kr⟩ := cd_mul w hk (count_mul w hp.1 hc pc)
  have rt : Within Q e o r t := within_trans w ⟨a,ha,ra⟩ ⟨e,count_one w,le⟩
  exact within_trans w (be_mono w hp.1 pj pp (packet_commute w kc pc kr))
    (be_mono w hk rt kr kt)

#print axioms byk_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
