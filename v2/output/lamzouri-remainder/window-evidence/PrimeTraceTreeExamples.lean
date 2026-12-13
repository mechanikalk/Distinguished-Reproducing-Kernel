import PrimeTraceTree

/-!
# Kernel checks of successful harmonic splits

Each proof evaluates the answer of the complete algorithm, including
the guards, the cofactor search and the recursive child checks.
-/

namespace CompactDualSpectrum

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem traceFourier_233687 : (traceFourier 233687).1 = some true := by decide +kernel

theorem traceFourier_636407 : (traceFourier 636407).1 = some true := by decide +kernel

theorem traceFourier_2149105433 : (traceFourier 2149105433).1 = some true := by decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFourier_233687
#print axioms CompactDualSpectrum.traceFourier_636407
#print axioms CompactDualSpectrum.traceFourier_2149105433
