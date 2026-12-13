import PrimeJacobianScalars
import PrimePlaneScalars
import PrimePlaneKernel

/-!
# Two poles in the normalized multiplicative character model

The root order for the additive phase construction is nR. In the
multiplicative construction the nonzero labels have order dividing
nR-1. The latter set includes both primitive cube roots of unity.
The theorem uses no particular numerical choice of either root.
-/

namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint order_prime)
open CompactDualSpectrum.Plane
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩

private theorem pole (χ : MulChar (ZMod nR) ℂ) (hi : Function.Injective χ)
    {a : ZMod nR} (hne : a ≠ 1) (h3 : a^3 = 1) :
    1 + χ a + χ a ^ 2 = 0 := by
  have h : (χ a)^3 = 1 := by rw [← map_pow, h3, map_one]
  have ha : χ a ≠ 1 := fun he => hne (hi (he.trans (map_one χ).symm))
  apply (mul_eq_zero.mp
    (show (χ a - 1)*(1 + χ a + χ a^2) = 0 by linear_combination h)).resolve_left
  exact sub_ne_zero.mpr ha

/-- Normalization fixes the label of the base point at one. Both
denominators vanish, and Lean's totalized reciprocal returns zero. -/
theorem two_poles (χ : MulChar (ZMod nR) ℂ) (hi : Function.Injective χ)
    (z : P256.E.Point → ℂ) (hz : ∀ k : ℕ, z (k • basePoint) = χ (k : ZMod nR)) :
    ∃ P Q, P ≠ Q ∧ (1 + z P + z P ^ 2 = 0) ∧ (1 + z Q + z Q ^ 2 = 0) ∧
      quadraticResponse (z P) = 0 ∧ quadraticResponse (z Q) = 0 := by
  obtain ⟨a,b,hab,ha,hb,ha3,hb3,_⟩ := P256.two_scalar_roots order_prime
  have at_scalar (a : ZMod nR) : z (a.val • basePoint) = χ a := by
    rw [hz, ZMod.natCast_zmod_val]
  refine ⟨a.val • basePoint,b.val • basePoint,?_,?_⟩
  · intro he
    apply hab
    apply hi
    rw [← at_scalar a, ← at_scalar b, he]
  · rw [at_scalar, at_scalar, quadraticResponse_eq, quadraticResponse_eq,
        pole χ hi ha ha3, pole χ hi hb hb3]
    simp

#print axioms two_poles

end CompactDualSpectrum.Direct
