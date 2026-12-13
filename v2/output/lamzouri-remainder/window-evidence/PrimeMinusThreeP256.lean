import PrimeCurveModes
import PrimeCubicModes
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Test the exceptional fibres on the supplied P-256 parameters

The two Jacobi symbols suffice for the nonsquare conclusions without
a primality hypothesis on the field modulus.
-/

namespace CompactDualSpectrum.GridComparison

def bR : ℤ := 41058363725152142129326129780047268409114441015993725554835256314039467401291

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p256_critical_symbols :
    jacobiSym (bR - 2) pR = -1 ∧ jacobiSym (bR + 2) pR = -1 := by
  unfold bR pR
  constructor <;> norm_num

theorem p256_no_critical_points (y : ZMod pR) :
    y^2 ≠ cubicTrace (1 : ZMod pR) + bR ∧ y^2 ≠ cubicTrace (-1 : ZMod pR) + bR := by
  obtain ⟨hm, hp⟩ := p256_critical_symbols
  constructor
  · intro h
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hm
    refine ⟨y, ?_⟩
    rw [← sq, h, cubicTrace, Int.cast_sub, Int.cast_ofNat]
    ring
  · intro h
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hp
    refine ⟨y, ?_⟩
    rw [← sq, h, cubicTrace, Int.cast_add, Int.cast_ofNat]
    ring

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.p256_critical_symbols
#print axioms CompactDualSpectrum.GridComparison.p256_no_critical_points
