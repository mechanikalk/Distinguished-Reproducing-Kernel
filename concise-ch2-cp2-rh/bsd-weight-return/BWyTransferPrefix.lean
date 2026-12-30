import BWsTogether
import BWySupport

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

/-- Restoring primes preserves each negative reading at its actual index. -/
theorem bwy_transfer_prefix (w : rw_marked Q e o f M D P)
    (tu : CountDvd Q e o t u)
    (read : BNpOnly Q e o (BSpRough Q e o u F) d y) (neg : Smaller Q e o y o) :
    BNpOnly Q e o (BSpRough Q e o t F) d y := by
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w neg ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev yo)⟩
  obtain ⟨pow,hit⟩ := read.resolve_right (fun bad => ny bad.2)
  obtain ⟨ok,dy⟩ := hit.resolve_left (fun bad => ny bad.2)
  exact .inl ⟨pow,.inr ⟨fun p hp pd pt => ok p hp pd (cd_trans w pt tu),dy⟩⟩

theorem bwy_transfer_keep (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (tu : CountDvd Q e o t u)
    (mass : BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o u F))) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t F)) :=
  bwy_support_mass w (bnp_only w (bsp_rough_data w data hu nu))
    (bnp_only w (bsp_rough_data w data ht nt)) (fun _ _ => bwy_transfer_prefix w tu) mass

#print axioms bwy_transfer_prefix
#print axioms bwy_transfer_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
