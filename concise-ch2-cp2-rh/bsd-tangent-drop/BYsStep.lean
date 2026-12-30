import BYsSmall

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

/-- Fix a signed lift of x. The two signs over r exhaust the outputs.
    One of them is the supplied predecessor y. -/
theorem bys_other (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BULine Q e o A B r x y) (nx : ¬ SameRow Q r x) :
    ∃ z, BULine Q e o A B r x z ∧
      ∀ t, BULine Q e o A B r x t → SameRow Q y t ∨ SameRow Q z t := by
  obtain ⟨ρ,_,_,_,_,first⟩ := byr_chord w line
  obtain ⟨σ,opp⟩ := (an_group w).reversible.onto ρ o
  obtain ⟨z,_,_,_,other⟩ := bcu_secant w hA hB (bcu_reverse w first.1 opp) first.2.1 nx
  refine ⟨z,(bcu_lines w other).1,?_⟩
  intro t hit
  obtain ⟨_,_,_,_,next⟩ := byr_first w first.2.1 (byr_swap w hit)
  have xr := fun (eq : SameRow Q x r) => nx (am_rev eq)
  rcases bdr_sign w first.1 next.2.1 with eq|inv
  · exact .inl (bcu_third w (byr_exchange w first) next xr am_refl eq).1
  exact .inr (bcu_third w (byr_exchange w other) next xr am_refl
    ((an_group w).cancel opp inv am_refl)).1

/-- The all-equal triple adds no position and need not be a true tangent. -/
def BYsStep (Q : X → X → Prop) (e o A B r x z : X) : Prop :=
  BULine Q e o A B r x z ∧ ¬ (SameRow Q r x ∧ SameRow Q r z)

def BYsCross (Q : X → X → Prop) (e o A B r : X) (H I : X → Prop) : Prop :=
  ∀ x z, H x → BYsStep Q e o A B r x z → I z

theorem bys_full (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (free : BUFree Q e o A B C r)
    (arm : BYsArm Q e o A B C H') (old : ∀ c, C c → H' c) (hit : H' r)
    (small : BYsSmall Q e o A B C H') (cross : BYsCross Q e o A B r H' H') :
    False := by
  apply small r (arm.1 r hit) free
  apply bys_action w hA hB arm.1 arm.2.1 old hit
  rintro x y z (cx|rx) hy line
  · exact arm.2.2 x y z cx hy line
  rcases hs_row_cases w r z with rz|nz
  · exact arm.2.1 r z hit rz
  exact cross y z hy ⟨byr_move w line (am_rev rx) am_refl am_refl,fun h => nz h.2⟩

/-- All old translates of the endpoint have their next outputs in
    the same arm as the two possible neighbours of the endpoint. -/
theorem bys_next (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (nx : ¬ C x)
    (away : ¬ BYsNear Q e o A B C r x)
    (arm : BYsArm Q e o A B C I') (all : ∀ t, BULine Q e o A B r x t → I' t) :
    BYsCross Q e o A B r (BYsNear Q e o A B C x) I' := by
  rintro y z near ⟨line,proper⟩
  rcases bys_transport w hA hB closed nx near line with cz|⟨ry,yz⟩|⟨t,hit,tz⟩
  · have xr := bys_near_trans w hA hB closed nx near
      (z := r) (.inr ⟨z,cz,byr_swap w line⟩)
    exact (away (bys_near_rev w xr)).elim
  · exact (proper ⟨ry,am_trans ry yz⟩).elim
  exact bys_include w arm (all t hit) tz

#print axioms bys_other
#print axioms BYsStep
#print axioms BYsCross
#print axioms bys_full
#print axioms bys_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
