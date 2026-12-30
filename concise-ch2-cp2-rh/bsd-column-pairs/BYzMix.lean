import BYzMixCount
import BYzSquare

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

/-- The sum of the products of two translated ordinate counts is
    p minus one, with p more exactly when the translations agree. -/
theorem byz_mix (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (ha : Whole Q e o a) (hb : Whole Q e o b) :
    ∃ s, BYzSum Q e o p (BYzProd Q e o (BYzRoot Q e o p a) (BYzRoot Q e o p b)) s ∧
      (BVAt Q e o p a b → ∃ z, IntrinsicSum Q s e z ∧ IntrinsicSum Q p p z) ∧
      (¬ BVAt Q e o p a b → IntrinsicSum Q s e p) := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,bd⟩ := grp.reversible.onto b a
  have hd := bpo_diff w ha hb (an_swap w bd)
  obtain ⟨t,ht,tp,dt⟩ := bv_reduce w hp (count_one w)
    (fun hit => bsp_avoid_unit w e p hp hit hit) hd am_one_left
  have bb : BVAt Q e o p b b := bv_equal w hp am_refl
  have test : BVAt Q e o p a b ↔ SameRow Q t o := by
    constructor
    · intro ab
      exact bv_unique w hp ht (rc_null am_refl) tp ⟨p,hp.1,hp.2.1,(zero p).1⟩
        dt (bv_diff w hp bb ab bd (zero b).2)
    intro blank
    exact bv_add w hp bb (bcv_at_move w dt am_refl blank) bd (zero b).2
  obtain ⟨m,_,sq⟩ := cd_mul w hp.1 hp.1
  obtain ⟨_,s,_,table,read⟩ := byz_mix_grid w hp ht sq
  obtain ⟨same,diff⟩ := byz_diff w hp two odd sq ht tp table read
  exact ⟨s,byz_mix_count w hp ha hb sq bd dt table read,fun ab => same (test.mp ab),
    fun miss => diff (fun blank => miss (test.mpr blank))⟩

#print axioms byz_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
