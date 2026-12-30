import BYzScan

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

/-- For each ordinate x there is a unique residue t below p making
    x squared agree with the translated value a + t. -/
theorem byz_range (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) :
    BCvRange Q e o p (fun x t => ∃ v, IntrinsicSum Q a t v ∧ BCvRoot Q e o p x v) := by
  have grp := an_group w
  have aa : BVAt Q e o p a a := bv_equal w hp am_refl
  constructor
  · intro x hx
    obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
    obtain ⟨d,ad⟩ := grp.reversible.onto a u
    have hd := bpo_diff w (.inl hu) ha (an_swap w ad)
    obtain ⟨t,ht,tp,dt⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hd am_one_left
    obtain ⟨v,av⟩ := grp.reversible.toProbeSum.total a t
    exact ⟨t,ht,tp,v,av,u,xx,bv_add w hp aa dt ad av⟩
  constructor
  · rintro x t u ht hu tp up ⟨v,av,r,xx,rv⟩ ⟨z,az,s,xx',sz⟩
    obtain ⟨d,ad⟩ := grp.reversible.onto a r
    have rz := bcv_at_move w sz (am_congr w xx' xx am_refl am_refl) am_refl
    exact bv_unique w hp ht hu tp up (bv_diff w hp aa rv ad av) (bv_diff w hp aa rz ad az)
  rintro x y t u ⟨v,av,root⟩ xy tu
  exact ⟨v,(ag_rows w am_refl tu am_refl).mp av,(bcv_root w hp).2.2 x y v v root xy am_refl⟩

#print axioms byz_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
