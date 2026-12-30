import BYaMass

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

/-- The full marked test at one and an arbitrarily prescribed
    failed finite bound can hold on the very same presentation.
    The endpoint here precedes the change of scale. -/
def BYaExample (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ p B h, IntrinsicSum Q e e p ∧ hs_cube Q e o p B ∧
    BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ BUIndependent Q e o o B e ∧
    BWsRun Q e o o B h e ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      ∃ r a b c d E J g x z y, rc_count Q e o r ∧ BXzScale Q e o o B E J r a b c d ∧
        Whole Q e o E ∧ Whole Q e o J ∧ BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧
        BXzAgreement Q e o o B h E J g r ∧ BUIndependent Q e o E J e ∧
        BWsRun Q e o E J g e ∧
        BOTotal Q e o (BODiv Q e o (BUCoeff Q e o E J g)) n x ∧
        am_mul Q e o n n z ∧ am_mul Q e o p x y ∧ IntrinsicSum Q z n y ∧ ¬ Box Q e o y z

theorem bya_example (w : rw_marked Q e o f M D P)
    (example₀ : BXzExample Q e o) : BYaExample Q e o := by
  obtain ⟨p,B,h,two,cube,mask,nh,first,delay⟩ := example₀
  have hb := bp_whole_cube w (.inl (rc_succ (count_one w) two)) cube
  have run := (bya_run w (.inl (rc_null am_refl)) hb mask nh (.inl am_refl)).mpr first
  refine ⟨p,B,h,two,cube,mask,nh,first,run,?_⟩
  intro n hn nn
  obtain ⟨r,a,b,c,d,E,J,g,x,z,y,hr,ch,hE,hJ,other,ng,same,ind,read,sq,py,late⟩ := delay n hn nn
  have az := (am_zero w ch.2.2.2.2.2.2.1).mpr (.inr am_refl)
  exact ⟨r,a,b,c,d,E,J,g,x,z,y,hr,ch,hE,hJ,other,ng,same,ind,
    (bya_run w hE hJ other ng (.inl az)).mpr ind,read,sq,py,late⟩

#print axioms BYaExample
#print axioms bya_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
