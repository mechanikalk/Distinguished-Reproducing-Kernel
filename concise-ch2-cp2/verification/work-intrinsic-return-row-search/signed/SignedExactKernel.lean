import ReturnArithmeticAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Rescale the output only. The inputs, multiplication rule and
    unit names are the same on both sides of the comparison. -/
def hs_rescale (Q : X → X → Prop) (e o c : X) (K : X → X → X → Prop)
    (x y z : X) : Prop :=
  ∃ t, K x y t ∧ am_mul Q e o c t z

/-- Any occurrence of multiplication by c supplies c times e.
    For a motion, use the very same image of e twice. -/
theorem hs_exact_factor (hit : am_mul Q e o c x y) : am_mul Q e o c e c := by
  rcases hit with ⟨zero,_⟩|⟨H,J,p,ec,_⟩
  · exact .inl ⟨zero,zero⟩
  exact .inr ⟨H,J,p,ec,ec⟩

/-- No scalar laws, chosen nonzero factor or marked geometry.
    The returned table itself witnesses that the factor acts. -/
theorem hs_exact_constant (unit : ConstantRow K o e)
    (same : ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) :
    ConstantRow K o c := by
  obtain ⟨_,_,hit⟩ := (same o o e).mpr (unit o)
  exact fun y => (same o y c).mp ⟨e,unit y,hs_exact_factor hit⟩

/-- The coefficient is determined at any one old unit reading
    if that reading is single valued up to contact rows. -/
theorem hs_exact_cell (one : K x y e) (single : ∀ z, K x y z → SameRow Q e z)
    (same : ∀ z, hs_rescale Q e o c K x y z ↔ K x y z) :
    SameRow Q e c := by
  obtain ⟨_,_,hit⟩ := (same e).mpr one
  exact single c ((same c).mp ⟨e,one,hs_exact_factor hit⟩)

/-- A scaled and an unscaled evaluation at the same unit can
    only agree if the coefficient represents the unit. -/
theorem hs_exact_necessary (unit : ConstantRow K o e)
    (unique : ∀ i, ConstantRow K o i → SameRow Q e i)
    (same : ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) :
    SameRow Q e c :=
  unique c (hs_exact_constant unit same)

/-- No output at the old unit can become the blank. The zero
    coefficient is excluded even without a uniqueness argument. -/
theorem hs_exact_zero (unit : ConstantRow K o e) (zero : Origin (Links K) o) :
    ¬ ∀ x y z, hs_rescale (Links K) e o o K x y z ↔ K x y z := by
  intro same
  have row := hs_exact_constant unit same
  exact zero o (.inl ⟨o,e,row o,unit⟩)

/-- If a non-unit factor actually acts, every column of the
    constant row supplies an explicit disagreement. -/
theorem hs_exact_mismatch (unit : ConstantRow K o e)
    (single : ∀ y z, K o y z → SameRow Q e z)
    (live : am_mul Q e o c x y) (diff : ¬ SameRow Q e c) (v : X) :
    hs_rescale Q e o c K o v c ∧ ¬ K o v c :=
  ⟨⟨e,unit v,hs_exact_factor live⟩,fun h => diff (single v c h)⟩

#print axioms hs_rescale
#print axioms hs_exact_factor
#print axioms hs_exact_constant
#print axioms hs_exact_cell
#print axioms hs_exact_necessary
#print axioms hs_exact_zero
#print axioms hs_exact_mismatch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
