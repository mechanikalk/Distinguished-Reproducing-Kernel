import BYgIncrease
import BYgMeet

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

/-- All comparisons use the given total G. No non-recovery test occurs
    here. The middle seed z precedes every request for a larger radius. -/
def BYgStep (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h i : X) (G : X → X → Prop) (C : X → Prop) (x : X) : Prop :=
  BYgOften Q e o f K L A B h i G (BYgOne Q e o C x) ∧
    ∀ y, BYgOften Q e o f K L A B h i G (fun r c H =>
      BZkRead Q e o r (fun a => C a ∨ SameRow Q x a) H y ∧ BYgOne Q e o C y r c H) →
        ∃ z, BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e)

/-- Recover the former strict test over identical seeds. -/
theorem byg_step (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYgStep Q e o f K L A B h i G C x ↔ BZkStep Q (BZkBox Q e o A B) C x := by
  have check := fun a => byg_test (C:=C) (x:=x) (y:=a) w kc lc hA hB mask nh path
  have fresh := fun a => byg_fresh (C:=C) (x:=a) w kc lc hA hB mask nh path
  have obs : ∀ T a, BZkBox Q e o A B T a ↔ BZkBox Q e o A B T a :=
    fun _ _ => ⟨fun h => h,fun h => h⟩
  have old := bzk_closed (C:=C) (A:=A) (B:=B) w
  constructor
  · rintro ⟨up,down⟩
    obtain ⟨live,no⟩ := (fresh x).mp up
    refine ⟨bzk_start w hA hB (.inr am_refl) live,no,?_⟩
    intro y xy ny
    obtain ⟨z,both⟩ := down y ((check y).mpr ⟨xy,ny⟩)
    exact ⟨z,byg_recover w kc lc mask path both⟩
  intro step
  obtain ⟨live,free⟩ := (bzk_step w hA hB obs old (obs C)).mp step
  refine ⟨(fresh x).mpr ⟨live,free.1⟩,?_⟩
  intro y up
  obtain ⟨xy,ny⟩ := (check y).mp up
  have ly := (bzk_closed w).1 y xy
  have fy := bu_replace free ((bzk_span w hA hB obs old (obs C) live).mp xy) ny
  obtain ⟨z,yz,nz,back⟩ := step.2.2 y xy ny
  exact ⟨z,byg_units w path (fun _ _ => byg_increase w kc lc hA hB mask nh ly fy yz nz back)⟩

#print axioms BYgStep
#print axioms byg_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
