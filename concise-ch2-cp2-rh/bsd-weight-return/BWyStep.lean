import BWyPack
import BWyDecay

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

/-- On the same retained columns, the earlier weight through n is bounded
    by three later weights through n squared plus j copies of the clearing. -/
theorem bwy_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (two : IntrinsicSum Q e e q) (qj : am_mul Q e o q j k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ Smaller Q e o k p) :
    ∀ n m l x y a b c z, rc_count Q e o n → ¬ SameRow Q n o →
      am_mul Q e o n n m → rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o m l →
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n x →
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) l) o m y →
      IntrinsicSum Q y y a → IntrinsicSum Q a y b → am_mul Q e o j l c →
      IntrinsicSum Q b c z → Within Q e o x z := by
  intro n m l x y a b c z hn _ nn hl nl cover first last yy ay jc bc
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have pass := bo_more path ij
  have err := (bwy_error w hA hB mask pass hr cut ht nt hl).1
  obtain ⟨g,scan⟩ := bo_exists w err (rc_null am_refl) hn
  have bound := bwy_decay w hA hB mask pass hr cut ht nt hn hl nl nn cover
    (rc_succ hi ij) (roc_live w hi ij) two qj (fun p hp pt => (big p hp pt).2) scan jc
  exact bwy_pack w hA hB mask path ij hr cut ht nt (fun p hp pt => (big p hp pt).1)
    hn nn hl nl cover first last yy ay scan bound bc

#print axioms bwy_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
