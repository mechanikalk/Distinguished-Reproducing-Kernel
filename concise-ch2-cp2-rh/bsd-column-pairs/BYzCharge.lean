import BYzDot
import BYzCenter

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

theorem byz_cross (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (fdata : BYzData Q e o F) (rows : ∀ x, rc_count Q e o x → BYzData Q e o (R' x))
    (cols : ∀ y, rc_count Q e o y → BYzData Q e o (fun x a => R' x y a)) :
    BYzData Q e o (fun y s => BYzSum Q e o p (BYzProd Q e o F (fun x t => R' x y t)) s) := by
  refine byz_sums (R':=fun y => BYzProd Q e o F (fun x t => R' x y t)) w
    (fun _ hy => byz_product w fdata (cols _ hy)) ?_ hp
  intro x hx
  have fixed : BYzData Q e o (fun _ t => F x t) :=
    ⟨fun _ _ => fdata.1 x hx,fun _ _ _ => fdata.2.1 x _ hx,
      fun _ _ _ _ _ _ => fdata.2.2 x x _ _ hx am_refl⟩
  exact byz_product w fixed (rows x hx)

/-- Sum a pointwise offset plus a common multiple over the same p
    residues. No choice of outputs can change the total. -/
theorem byz_charge (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (fdata : BYzData Q e o F) (gdata : BYzData Q e o G)
    (ht : rc_count Q e o t)
    (law : ∀ x a b c, rc_count Q e o x → F x a → G x b → am_mul Q e o p b c →
      IntrinsicSum Q t c a)
    (left : BYzSum Q e o p F u) (right : BYzSum Q e o p G v)
    (tp : am_mul Q e o t p i) (pv : am_mul Q e o p v j) : IntrinsicSum Q i j u := by
  have fixed := byz_const w (.inl ht)
  have mult := byz_product w (byz_const w (.inl hp.1)) gdata
  obtain ⟨a,all⟩ := byz_exist w fixed hp.1
  obtain ⟨b,some⟩ := byz_exist w mult hp.1
  have ai := am_congr w (byz_constant w (.inl ht) hp.1 all) tp am_refl am_refl
  have bj := am_congr w (byz_center_scale w hp gdata right some) pv am_refl am_refl
  apply (ag_rows w ai bj am_refl).mp
  refine byz_add w mult fdata ?_ all some left
  rintro x u v z hx ut ⟨a,b,ap,xb,ab⟩ xz
  exact (ag_rows w (am_rev ut) am_refl am_refl).mp
    (law x z b v hx xz xb (am_move w ab ap am_refl am_refl))

#print axioms byz_cross
#print axioms byz_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
