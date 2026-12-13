import PrimeDirectCode

/-!
# Executable checks at a pair of opposite P-256 points

The first two kernel orders here use x = 8. For the second order,
1 + 8 + 8² = 73 and 73³ = 389017. These checks are on coordinate
representatives and require no index for either point.
-/
namespace CompactDualSpectrum.Direct.Examples

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def ordinate : ℕ :=
  82784132184742902406611976374283817475915538652053173371854007222633983132083

theorem on_curve : P256.E.Nonsingular 8 ordinate := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  decide +kernel

def sample : P256.E.Point := .some _ _ on_curve

theorem raw_pair :
    raw sample = some (8,ordinate) ∧ raw (-sample) = some (8,pR-ordinate) := by
  rw [sample, WeierstrassCurve.Affine.Point.neg_some]
  decide +kernel

theorem sample_values :
    encode 2 (raw sample) = (1, -1/389017, (1/389017)^2) ∧
    encode 2 (raw (-sample)) = (1, 1/389017, (1/389017)^2) ∧
    encode 2 none = (1,0,0) := by
  rw [raw_pair.1,raw_pair.2]
  decide +kernel

#eval encode 2 (some (8,ordinate))
#eval encode 2 (some (8,pR-ordinate))
#eval encode 3 (some (8,ordinate))
#eval encode 2 none

#print axioms on_curve
#print axioms raw_pair
#print axioms sample_values

end CompactDualSpectrum.Direct.Examples
