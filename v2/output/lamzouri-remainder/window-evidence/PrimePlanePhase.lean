import PrimeTransportCard
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A faithful circle character of the P-256 point group

The verified generator and cardinality identify this finite group with
the additive group of residues modulo `nR`. Pulling the standard character
back along that abstract isomorphism gives a unit complex phase for every
point. The proof is noncomputable and supplies no evaluation procedure.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩

/-- A faithful character sending elliptic addition to multiplication on the unit circle. -/
theorem exists_phase :
    ∃ z : P256.E.Point → ℂ, Function.Injective z ∧ z 0 = 1 ∧
      (∀ P Q, z (P + Q) = z P * z Q) ∧ (∀ P, ‖z P‖ = 1) := by
  have hg : ∀ P, P ∈ AddSubgroup.zmultiples basePoint := by
    rw [base_generates]
    exact fun _ => AddSubgroup.mem_top _
  let e : P256.E.Point ≃+ ZMod nR := (zmodAddEquivOfGenerator hg card_points).symm
  refine ⟨fun P => ZMod.stdAddChar (e P), ZMod.injective_stdAddChar.comp e.injective,
    ?_, ?_, ?_⟩
  · simp only [map_zero, AddChar.map_zero_eq_one]
  · intro P Q
    simp only [map_add, AddChar.map_add_eq_mul]
  · intro P
    exact Circle.norm_coe (ZMod.toCircle (e P))

#print axioms exists_phase

end CompactDualSpectrum.Plane
