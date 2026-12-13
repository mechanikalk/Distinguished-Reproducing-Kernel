import PrimeMinusThreeP256

/-!
# The second trace harmonic and tangent doubling at the supplied P-256 generator

The two occurrences of the harmonic in the tangent formulas have different
offsets. All coordinate checks use the residue ring, with an explicit
inverse of the tangent denominator.
-/

namespace CompactDualSpectrum.GridComparison

def xR : ℕ := 48439561293906451759052585252797914202762949526041747995844080717082404635286
def yR : ℕ := 36134250956749795798585127919587881956611106672985015071877198253568414405109

/-- The second trace harmonic at the supplied abscissa. -/
def h2R : ℕ := 69187469364232031836548821531971153808731075654725806004116076052366752432010

/-- The inverse of twice the supplied ordinate. -/
def inv2yR : ℕ := 56574125023949875979384902335110527424677819735484098786822054576870411640858

def slopeR : ℕ := 73404963663004311880882944372748989162084677934852963787452504780932599885725
def x2R : ℕ := 56515219790691171413109057904011688695424810155802929973526481321309856242040
def y2R : ℕ := 3377031843712258259223711451491452598088675519751548567112458094635497583569

theorem p256_generator_on_curve :
    (yR : ZMod pR)^2 = (xR : ZMod pR)^3 - 3 * xR + bR := by
  decide +kernel

theorem p256_harmonic_value :
    (xR : ZMod pR)^2 - 2 = (h2R : ZMod pR) := by
  decide +kernel

theorem p256_tangent :
    (2 * yR : ZMod pR) * inv2yR = 1 ∧
      (2 * yR : ZMod pR) * slopeR = 3 * (xR : ZMod pR)^2 - 3 ∧
      (x2R : ZMod pR) = (slopeR : ZMod pR)^2 - 2 * xR ∧
      (y2R : ZMod pR) = slopeR * ((xR : ZMod pR) - x2R) - yR ∧
      (y2R : ZMod pR)^2 = (x2R : ZMod pR)^3 - 3 * x2R + bR := by
  decide +kernel

theorem p256_harmonic_separation :
    (h2R : ZMod pR) ≠ x2R ∧
      (h2R : ZMod pR) ≠ 1 ∧ (h2R : ZMod pR) ≠ -1 ∧
      (h2R : ZMod pR) ≠ bR ∧ (h2R : ZMod pR) ≠ -(bR : ZMod pR) ∧
      (x2R : ZMod pR) ≠ 1 ∧ (x2R : ZMod pR) ≠ -1 ∧
      (x2R : ZMod pR) ≠ bR ∧ (x2R : ZMod pR) ≠ -(bR : ZMod pR) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p256_generator_symbols :
    jacobiSym ((xR : ℤ) - 2) pR = -1 ∧ jacobiSym ((xR : ℤ) + 2) pR = -1 := by
  unfold xR pR
  constructor <;> norm_num

/-- Both x(G) and b miss the entire image of the second trace harmonic.
The two positive offsets are nonsquares, independently of a primality proof. -/
theorem p256_no_second_preimages (t : ZMod pR) :
    t^2 - 2 ≠ (xR : ZMod pR) ∧ t^2 - 2 ≠ (bR : ZMod pR) := by
  constructor
  · intro he
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one p256_generator_symbols.2
    refine ⟨t, ?_⟩
    rw [Int.cast_add, Int.cast_natCast, Int.cast_ofNat, ← he, sub_add_cancel, sq]
  · intro he
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one p256_critical_symbols.2
    refine ⟨t, ?_⟩
    rw [Int.cast_add, Int.cast_ofNat, ← he, sub_add_cancel, sq]

/-- A different input to the second harmonic does give x(2G). -/
theorem p256_doubled_preimage :
    ∃ t : ZMod pR, t^2 - 2 = (x2R : ZMod pR) ∧ t ≠ xR ∧ t ≠ -(xR : ZMod pR) := by
  refine ⟨11491387664354159532486586335878258264331173200140919917796583562224958595183, ?_⟩
  decide +kernel

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.p256_generator_on_curve
#print axioms CompactDualSpectrum.GridComparison.p256_harmonic_value
#print axioms CompactDualSpectrum.GridComparison.p256_tangent
#print axioms CompactDualSpectrum.GridComparison.p256_harmonic_separation
#print axioms CompactDualSpectrum.GridComparison.p256_generator_symbols
#print axioms CompactDualSpectrum.GridComparison.p256_no_second_preimages
#print axioms CompactDualSpectrum.GridComparison.p256_doubled_preimage
