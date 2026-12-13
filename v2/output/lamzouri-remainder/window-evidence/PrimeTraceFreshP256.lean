import PrimeTraceDiscoveryWork
import PrimeTraceP256

/-!
# A P-256 field certificate discovered from the factor list

The reduction below runs the split-seed search without supplying a
witness. The proof of primality uses the earlier certificates for
the factors of the predecessor. It does not invoke p256_field_prime.
-/

namespace CompactDualSpectrum.GridComparison

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-- The first nontrivial base already suffices. -/
theorem p256_discovered :
    traceDiscovery pR traceFactorsB = ⟨true,2,1⟩ := by
  have h : (traceDiscovery pR traceFactorsB).accepts = true ∧
      (traceDiscovery pR traceFactorsB).probes = 2 ∧
      (traceDiscovery pR traceFactorsB).scans = 1 := by decide +kernel
  generalize traceDiscovery pR traceFactorsB = r at *
  cases r
  simp only at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem p256_from_discovery : pR.Prime := by
  apply (traceDiscover_iff (n := pR) (by decide +kernel) (by decide +kernel)
    traceFactorsB_prime).mp
  exact congrArg TraceResult.accepts p256_discovered

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.p256_discovered
#print axioms CompactDualSpectrum.GridComparison.p256_from_discovery
