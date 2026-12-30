import BYgCompare
import BRootReturn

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

/-- Use the two points on the inherited cubic in the very same
    observation. Both give a first increase. Only x gives the pair. -/
def BYgDemo (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  ∃ n B h x y a d t z, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧
    Whole Q e o B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
    am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧ am_mul Q e o d t e ∧
    IntrinsicSum Q n a o ∧ BUPoint Q e o o B x y ∧ BUPoint Q e o o B a o ∧
    ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
      BYgLate Q e o f K L o B h (fun r c H =>
        BYgOne Q e o (fun _ => False) x r c H ∧ BYgOne Q e o (fun _ => False) a r c H ∧
        BYgPair Q e o (fun _ => False) x z k l r c H ∧
        ∀ u, ¬ BYgPair Q e o (fun _ => False) a u e e r c H)

theorem byg_demo (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (root : BRootResult Q e o K L) : BYgDemo Q e o f K L := by
  obtain ⟨_,n,_,B,h,x,y,a,d,t,_,two,cube,_,mask,nh,nn,xn,dt,na,pt,free,stop,_⟩ := root.2.2
  have hB := bp_whole_cube w (.inl (rc_succ (count_one w) two)) cube
  obtain ⟨z,both⟩ := byg_compare w kc lc (.inl (rc_null am_refl)) hB mask nh pt free stop
  exact ⟨n,B,h,x,y,a,d,t,z,two,cube,hB,mask,nh,nn,xn,dt,na,pt,stop,both⟩

#print axioms BYgDemo
#print axioms byg_demo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
