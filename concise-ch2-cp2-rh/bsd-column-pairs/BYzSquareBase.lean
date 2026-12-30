import BYyModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Read the difference of two squares in the given prime grid. -/
def BYzDiff (Q : X → X → Prop) (e o p t y z : X) : Prop :=
  ∃ a b c, am_mul Q e o y y a ∧ am_mul Q e o z z b ∧ IntrinsicSum Q b t c ∧
    BVAt Q e o p a c

theorem byz_sq_iff (w : rw_marked Q e o f M D P)
    (yy : am_mul Q e o y y a)
    (zz : am_mul Q e o z z b) (bt : IntrinsicSum Q b t c) :
    BYzDiff Q e o p t y z ↔ BVAt Q e o p a c := by
  refine ⟨?_,fun hit => ⟨a,b,c,yy,zz,bt,hit⟩⟩
  rintro ⟨a',b',c',yy',zz',bt',hit⟩
  have bb := am_congr w zz' zz am_refl am_refl
  exact bv_at_move w hit (am_congr w yy' yy am_refl am_refl)
    ((an_group w).single ((ag_rows w bb am_refl am_refl).mp bt') bt)

/-- Name the difference of the two ordinates by its residue. -/
def BYzSqGap (Q : X → X → Prop) (e o p y z d : X) : Prop :=
  ∃ x, IntrinsicSum Q z x y ∧ BVAt Q e o p x d

theorem byz_sq_rev (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ab : BVAt Q e o p a b) : BVAt Q e o p b a := by
  obtain ⟨c,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  exact bv_diff w hp ab (bv_equal w hp am_refl) (an_swap w ba) ba

theorem byz_sq_chain (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ab : BVAt Q e o p a b) (bc : BVAt Q e o p b c) : BVAt Q e o p a c := by
  obtain ⟨v,bv,nv⟩ := ab
  obtain ⟨u,cu,nu⟩ := bc
  obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨t,az_rotate w cu uv bv,bv_null_add w hp nu nv uv⟩

#print axioms BYzDiff
#print axioms byz_sq_iff
#print axioms BYzSqGap
#print axioms byz_sq_rev
#print axioms byz_sq_chain

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
