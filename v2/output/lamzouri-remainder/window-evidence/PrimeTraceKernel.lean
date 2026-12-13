import PrimeTraceLadder
import PrimeHarmonicP256

/-!
# Kernel checks of two high reciprocal modes

The binary trace evaluator reduces directly on the supplied P-256 modulus.
These two checks establish returns at the specified frequencies. An exact
order also requires excluding returns at the proper divisor frequencies.
-/

namespace CompactDualSpectrum

def traceResidue (n x k : ℕ) : ℕ := (traceFast (x : ZMod n) k).val

theorem traceResidue_eq {n : ℕ} [NeZero n] (x k : ℕ) :
    traceResidue n x k = (traceFast (x : ZMod n) k).val := rfl

namespace GridComparison

theorem p256_trace_b_return : traceResidue pR bR.toNat (pR - 1) = 2 := by
  decide +kernel

theorem p256_trace_generator_return : traceResidue pR xR ((pR - 1) / 3) = 2 := by
  decide +kernel

end GridComparison
end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceResidue_eq
#print axioms CompactDualSpectrum.GridComparison.p256_trace_b_return
#print axioms CompactDualSpectrum.GridComparison.p256_trace_generator_return
