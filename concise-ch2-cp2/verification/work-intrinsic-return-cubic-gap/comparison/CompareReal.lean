import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReturnCubicGapRecord

/- Independent test of the conditional separation theorem. Only this
   comparison uses Mathlib. The real instance is adapted from the
   ClaudeComplex comparison supplied with the field model. -/


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)


namespace ExternalTest
open Concise.ClaudeModel

noncomputable section
local instance realFld : Fld ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  conj := id
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  one_ne_zero := one_ne_zero
  dec := fun _ _ => Classical.em _
  aniso := fun a b k => by
    have k' : a * a + b * b = 0 := k
    have ha := mul_self_nonneg a
    have hb := mul_self_nonneg b
    exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩
  pyth := fun a b => ⟨Real.sqrt (a * a + b * b), by
    show Real.sqrt (a * a + b * b) * Real.sqrt (a * a + b * b) = a * a + b * b
    exact Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))⟩


/-- Mathlib's real field provides the second example. -/
theorem two_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D') := by
  apply cb_distinct (B:=ℝ) (fun _ => rfl)
  · intro a
    rcases le_total 0 a with ha|ha
    · exact .inl ⟨_,Real.mul_self_sqrt ha⟩
    exact .inr ⟨_,Real.mul_self_sqrt (neg_nonneg.mpr ha)⟩
  have h := Real.rpow_inv_natCast_pow (x:=(1:ℝ)+1) (by exact add_nonneg zero_le_one zero_le_one)
    (n:=3) (by decide)
  rw [pow_succ, pow_two] at h
  exact ⟨_,h⟩

/-- This is the negation of the right side of cx_universal. -/
theorem no_single_orbit :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D) := by
  intro all
  obtain ⟨X,Y,Q,R,e,E,K,L,C,D,h,j,_,_,gap⟩ := two_examples
  obtain ⟨G,left,right,k,_⟩ := all X Y Q R e E K L C D h j
  exact (gap G left right).1 k

theorem no_single_fixed_line :
    ¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e f o : X) (E F O : Y), rf_law Q e o → Start Q e f o →
      rf_law R E O → Start R E F O → ∃ T, cx_line Q e f R E F T) :=
  fun all => no_single_orbit (cx_universal.mp all)

#print axioms no_single_fixed_line
#print axioms no_single_orbit
#print axioms cb_distinct
#print axioms two_examples
end
end ExternalTest

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
