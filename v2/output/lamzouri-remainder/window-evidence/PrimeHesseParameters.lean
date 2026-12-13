import PrimeK3Hesse
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Which of the two finite partners occur in the slope pencil?

The projective parameter is λ in H + λF. Finite K3 slopes give λ = -m².
The witnesses are parameters of cubics and make no choices of curve points.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

open K3Hesse
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def first : F :=
  76589686765280215024925949184811001355365342218207901350641152132288742399005
def second : F :=
  17468594657956595223524600307702698925445668782656664894567597079149977968704

/-- Equality of the j-invariants after clearing the two nonzero
discriminants and cancelling the common nonzero factors. -/
def SameJ (l : F) : Prop :=
  hesseDisc (bR:F) l ≠ 0 ∧
  (bR:F)^2 * (hesseA (bR:F) l)^3 + 27*(hesseB (bR:F) l)^2 = 0

theorem two_members :
    first ≠ second ∧ first ≠ 0 ∧ second ≠ 0 ∧ SameJ first ∧ SameJ second := by
  unfold SameJ
  decide +kernel

theorem first_is_slope : ∃ m : F, -m^2 = first := by
  exact ⟨40613929281594477484614771797400497120377419891757594232406934207476656360516,
    by decide +kernel⟩

theorem second_not_slope (m : F) : -m^2 ≠ second := by
  let w : F := 49042363541005063764704519939226753735076666797410164236439090983311314350735
  have hw : w^2 = second := by unfold w; decide +kernel
  have hne : w ≠ 0 := by unfold w; decide +kernel
  intro he
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hne (hw.trans he.symm)
    (by decide +kernel)

/-- If at most two finite partners are possible, there cannot be a
third, and precisely one of the two has a rational slope. -/
theorem unique_slope_member
    (bound : ∀ a b c : F, SameJ a → SameJ b → SameJ c → a = b ∨ a = c ∨ b = c) :
    (∀ l : F, SameJ l ↔ l = first ∨ l = second) ∧
    (∀ m : F, SameJ (-m^2) ↔ -m^2 = first) := by
  obtain ⟨hne,_,_,hf,hs⟩ := two_members
  have hall (l : F) : SameJ l ↔ l = first ∨ l = second := by
    constructor
    · intro h
      rcases (bound first second l hf hs h).resolve_left hne with he | he
      · exact Or.inl he.symm
      · exact Or.inr he.symm
    · rintro (rfl|rfl)
      · exact hf
      · exact hs
  exact ⟨hall, fun m => by rw [hall, or_iff_left (second_not_slope m)]⟩

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.two_members
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.first_is_slope
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.second_not_slope
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.unique_slope_member
