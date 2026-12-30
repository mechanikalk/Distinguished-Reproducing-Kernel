import BSpLayer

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

/-- Exclude the same primes before applying the last divisor pass. -/
theorem bcd_thin (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (thin : BOThin Q e o (BODiv Q e o G)) :
    BOThin Q e o (BODiv Q e o (BSpRough Q e o t G)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bsp_rough_data w data ht nt
  have step : IntrinsicSum Q o e e := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have early := bsp_layer w hA hB mask path (j := e)
    ⟨_,bo_more (bo_begin am_refl) step,thin⟩ ht nt
  exact (bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl)
    (bo_more (bo_begin am_refl) step) am_refl).mp early

#print axioms bcd_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
