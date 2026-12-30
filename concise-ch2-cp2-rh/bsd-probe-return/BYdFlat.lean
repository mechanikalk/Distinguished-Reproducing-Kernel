import BYdInside
import BYdRecover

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

/-- On the existing cubic with constant term 2³ one free enlargement
    suffices for every prescribed multiplicity. The same marks return
    that multiplicity on every depth, yet none is a further free seed. -/
def BYdFlat (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ d B h x y, IntrinsicSum Q e e d ∧ hs_cube Q e o d B ∧
    Whole Q e o B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
    BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
    ∀ t i, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o i →
      ∃ F, BCuList Q e o o B i F ∧ BYdRecover Q e o o B h i F ∧
        ∀ u v, F u v → BSrPoles Q e o o B t u ∧ BUSpan Q e o o B (fun _ => False) x u ∧
          BUFree Q e o o B (fun _ => False) u ∧
          ¬ BUFree Q e o o B (BUSpan Q e o o B (fun _ => False) x) u

theorem byd_flat (w : rw_marked Q e o f M D P) (pair : BClPair Q e o) :
    BYdFlat Q e o := by
  obtain ⟨d,B,h,x,y,_,two,cube,hB,mask,nh,pt,free,_⟩ := pair
  have hA : Whole Q e o o := .inl (rc_null am_refl)
  have closed := (bu_closed w (bu_begin (A:=o) (B:=B) (s:=o) am_refl)).2
  refine ⟨d,B,h,x,y,two,cube,hB,mask,nh,pt,free,?_⟩
  intro t i ht nt hi
  obtain ⟨F,list,all⟩ := byd_inside w hA hB mask nh ht nt closed ⟨y,pt⟩ free hi
  exact ⟨F,list,byd_recover w hA hB mask nh hi list,all⟩

#print axioms BYdFlat
#print axioms byd_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
