import BLjPair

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Reading the two locations suffices, independently of the size test. -/
theorem blj_all (w : rw_marked Q e o f M D P)
    (pair : BLjPair Q e o F E p) : BSpSame Q e o F E p := by
  obtain ⟨k,j,l,d,b,_,hk,kj,jl,dp,_,bp,_,_,_,_,all⟩ := pair
  intro i G path iE
  rcases (all i G path iE).2.1 with ⟨y,dy,neg,_⟩|⟨_,y,by',neg,_⟩
  · exact ⟨j,d,y,dp,roc_live w hk kj,dy,neg⟩
  exact ⟨l,b,y,bp,roc_live w (rc_succ hk kj) jl,by',neg⟩

/-- Requiring a negative entry at every layer through E gives the
    very same prime test as at depth zero, outside one finite set. -/
theorem blj_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hE : rc_count Q e o E) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      (BSpSame Q e o (BUCoeff Q e o A B h) E p ↔ BSpRed Q e o (BUCoeff Q e o A B h) p) ∧
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BSpRed Q e o G p → BLjPair Q e o (BUCoeff Q e o A B h) E p) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        (BSpRed Q e o G p ↔ BLjPair Q e o (BUCoeff Q e o A B h) E p)) := by
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have start : Within Q e o o E :=
    ⟨E,hE,((an_group w).reversible.toProbeSum.zero (ra_origin w) E).1⟩
  refine bv_map (blj_tail w hA hB mask nh hE) ?_
  rintro p hp ⟨keep,back⟩
  have up : ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BSpRed Q e o G p → BLjPair Q e o (BUCoeff Q e o A B h) E p :=
    fun _ _ path => blj_pair w data one hp
      (fun _ _ step le _ _ jl pos => (back _ _ step le _ _ jl pos).2) path
  exact ⟨keep,⟨fun all => all o _ (bo_begin am_refl) start,
    fun red => blj_all w (up o _ (bo_begin am_refl) red)⟩,up,
    fun i G path iE => ⟨up i G path,fun pair => blj_all w pair i G path iE⟩⟩

#print axioms blj_all
#print axioms blj_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
