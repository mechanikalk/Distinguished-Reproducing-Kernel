import BWyRun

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

/-- All simultaneous prime tests in BWsRun at depth k reduce exactly
    to the independent chain there and the same run at depth zero. -/
theorem bwy_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BWsRun Q e o A B h k ↔ BUIndependent Q e o A B k ∧ BWsRun Q e o A B h o := by
  have split := fun j => bwy_run (k := j) w hA hB mask nh (i := o) (bo_begin am_refl)
  constructor
  · intro run
    obtain ⟨chain,mass⟩ := (split k).mp run
    exact ⟨chain,(split o).mpr ⟨⟨_,bu_begin am_refl⟩,mass⟩⟩
  rintro ⟨chain,start⟩
  exact (split k).mpr ⟨chain,((split o).mp start).2⟩

/-- Any one fading layer suffices for the common factor. -/
theorem bwy_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) i) :
    BWsRun Q e o A B h o := by
  obtain ⟨G,path,thin⟩ := fade
  exact (bwy_run w hA hB mask nh path).mpr ⟨⟨_,bu_begin am_refl⟩,
    fun _ => bwy_transfer w hA hB mask nh path thin path⟩

/-- The exact outstanding comparison still uses BOFades at the
    requested depth. The zero run guards against a vacuous comparison. -/
theorem bwy_claim (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BUClaim Q e o A B h ↔ BWsRun Q e o A B h o ∧
      ∀ k, rc_count Q e o k →
        (BWsRun Q e o A B h k ↔ BOFades Q e o (BUCoeff Q e o A B h) k) := by
  have split : BWsRun Q e o A B h o → ∀ k,
      BWsRun Q e o A B h k ↔ BUIndependent Q e o A B k :=
    fun base _ => (bwy_split w hA hB mask nh).trans
      ⟨fun pair => pair.1,fun chain => ⟨chain,base⟩⟩
  constructor
  · intro claim
    have base := bwy_start w hA hB mask nh
      ((claim o (rc_null am_refl)).mp ⟨_,bu_begin am_refl⟩)
    exact ⟨base,fun k hk => (split base k).trans (claim k hk)⟩
  rintro ⟨base,tests⟩ k hk
  exact (split base k).symm.trans (tests k hk)

#print axioms bwy_split
#print axioms bwy_start
#print axioms bwy_claim
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
