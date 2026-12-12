import Drk.Papers.NoFreeParameters.QuaternionicSymmetricCubeDualAudit
import Drk.Papers.NoFreeParameters.RadialSymmetricPowerEnergy

/-!
The nine-probe Gram test for arbitrary symmetric powers of the SAME standard
quaternion matrix evaluated at the full noncompact inverse. The scalar corner
is extracted from homogeneous polynomial substitution; it is a necessary test
at one fixed value vector, not a claim that its line is invariant. An optional
real radial multiplier is retained explicitly. The later scalar asymptotic
calculation is matched to the actual quaternion pair counts here.

This audits this specific family of enlarged-fiber dual formulas, not all
possible quaternionic or octonionic reproductive realizations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicSymmetricPowerDual

open Quaternion
open scoped RealInnerProductSpace
open QuaternionicSymmetricCubeDualAudit (fundamental)

/-- Highest pure homogeneous polynomial, before matrix substitution. -/
-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.highestPolynomial
def highestPolynomial (m : ℕ) (z : Fin 2 → ℂ) : ℂ := z 0 ^ m

/-- Its coefficient at the highest coordinate after the actual degree-m action. -/
-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.highestCoefficient
def highestCoefficient (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  highestPolynomial m (A.mulVec ![1, 0])

-- Review role: BRIDGE | QuaternionicSymmetricPowerDual.highest_coefficient
theorem highest_coefficient (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    highestCoefficient m A = A 0 0 ^ m := by
  simp [highestCoefficient, highestPolynomial, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The actual inverse-pair coefficient, with the radial multiplier unsuppressed. -/
-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.readout
def readout (m : ℕ) (s : ℝ) (q w : ℍ) : ℂ :=
  (normSq (1 - q * star w) ^ s : ℝ) *
    highestCoefficient m (fundamental (1 - q * star w)⁻¹)

-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.probe
def probe (r : ℝ) : Fin 9 → ℍ :=
  ![0, ⟨r, 0, 0, 0⟩, ⟨-r, 0, 0, 0⟩,
    ⟨0, r, 0, 0⟩, ⟨0, -r, 0, 0⟩,
    ⟨0, 0, r, 0⟩, ⟨0, 0, -r, 0⟩,
    ⟨0, 0, 0, r⟩, ⟨0, 0, 0, -r⟩]

-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.coefficient
def coefficient : Fin 9 → ℝ := ![-8, 1, 1, 1, 1, 1, 1, 1, 1]

-- Review role: SUPPORT | QuaternionicSymmetricPowerDual.energy
def energy (m : ℕ) (s r : ℝ) : ℝ :=
  ∑ i, ∑ j, coefficient i * coefficient j * (readout m s (probe r i) (probe r j)).re

/-- These are the origin, diagonal, opposite, two complex phases, and the
remaining orthogonal pairs. The table is derived below from quaternion products. -/
private def pairKind : Fin 9 → Fin 9 → ℕ :=
  !![0,0,0,0,0,0,0,0,0;
     0,1,2,3,4,5,5,5,5;
     0,2,1,4,3,5,5,5,5;
     0,4,3,1,2,5,5,5,5;
     0,3,4,2,1,5,5,5,5;
     0,5,5,5,5,1,2,3,4;
     0,5,5,5,5,2,1,4,3;
     0,5,5,5,5,4,3,1,2;
     0,5,5,5,5,3,4,2,1]

private def denominatorTable (a : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then (1-a)^2 else if k = 2 then (1+a)^2 else 1+a^2

private def numeratorTable (a : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else if k = 1 then (1-a : ℝ) else if k = 2 then (1+a : ℝ)
  else if k = 3 then 1-Complex.I*(a:ℂ) else if k = 4 then 1+Complex.I*(a:ℂ) else 1

set_option maxHeartbeats 1600000 in
private theorem pair_denominator (r : ℝ) (i j : Fin 9) :
    normSq (1 - probe r i * star (probe r j)) = denominatorTable (r^2) (pairKind i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairKind] <;>
    norm_num [probe, denominatorTable, Quaternion.normSq_def', pow_two]

set_option maxHeartbeats 6000000 in
private theorem pair_numerator (r : ℝ) (i j : Fin 9) :
    fundamental (star (1 - probe r i * star (probe r j))) 0 0 =
      numeratorTable (r^2) (pairKind i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairKind] <;>
    apply Complex.ext <;>
    norm_num [probe, numeratorTable, fundamental, pow_two]

private theorem inverse_corner (q : ℍ) :
    fundamental q⁻¹ 0 0 = ((normSq q)⁻¹ : ℝ) * fundamental (star q) 0 0 := by
  apply Complex.ext <;> simp [fundamental, Quaternion.inv_def]

private def cornerTable (a : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else if k = 1 then ((1-a)⁻¹ : ℝ) else if k = 2 then ((1+a)⁻¹ : ℝ)
  else if k = 3 then (1+Complex.I*(a:ℂ))⁻¹ else if k = 4 then (1-Complex.I*(a:ℂ))⁻¹
  else ((1+a^2)⁻¹ : ℝ)

private theorem cornerTable_formula (a : ℝ) (ha : a < 1) (ha0 : 0 ≤ a) (k : ℕ) :
    ((denominatorTable a k)⁻¹ : ℝ) * numeratorTable a k = cornerTable a k := by
  have hm : 1-a ≠ 0 := by linarith
  have hp : 1+a ≠ 0 := by linarith
  have hd : 1+a^2 ≠ 0 := by positivity
  simp only [denominatorTable, numeratorTable, cornerTable]
  split_ifs <;> apply Complex.ext <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two] <;>
    field_simp

private theorem pair_corner (r : ℝ) (hr : r^2 < 1) (i j : Fin 9) :
    fundamental (1 - probe r i * star (probe r j))⁻¹ 0 0 =
      cornerTable (r^2) (pairKind i j) := by
  rw [inverse_corner, pair_denominator, pair_numerator]
  exact cornerTable_formula (r^2) hr (sq_nonneg r) _

private def pairValue (m : ℕ) (s a : ℝ) (k : ℕ) : ℝ :=
  denominatorTable a k ^ s * (cornerTable a k ^ m).re

private theorem readout_pairValue (m : ℕ) (s r : ℝ) (hr : r^2 < 1) (i j : Fin 9) :
    (readout m s (probe r i) (probe r j)).re = pairValue m s (r^2) (pairKind i j) := by
  simp only [readout, highest_coefficient, pair_denominator, pair_corner r hr,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pairValue]

set_option maxHeartbeats 1600000 in
private theorem energy_pairCount (m : ℕ) (s r : ℝ) (hr : r^2 < 1) :
    energy m s r = 8*pairValue m s (r^2) 1 + 8*pairValue m s (r^2) 2 +
      8*pairValue m s (r^2) 3 + 8*pairValue m s (r^2) 4 +
      32*pairValue m s (r^2) 5 - 64 := by
  have hzero : pairValue m s (r^2) 0 = 1 := by simp [pairValue, denominatorTable, cornerTable]
  simp only [energy, readout_pairValue m s r hr]
  norm_num [coefficient, pairKind, Fin.sum_univ_succ, hzero]
  ring

private theorem real_power_cancellation (m : ℕ) (s x : ℝ) (hx : 0 < x) :
    (x^2)^s * (x⁻¹)^m = x^(2*s-(m:ℝ)) := by
  rw [Real.rpow_sub hx, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
  congr 1
  simpa using (Real.rpow_natCast_mul (le_of_lt hx) 2 s).symm

/-- The diagonal comes from the same inverse and the same radial multiplier. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.readout_diagonal
theorem readout_diagonal (m : ℕ) (s : ℝ) (q : ℍ) (hq : normSq q < 1) :
    readout m s q q = ((1-normSq q)^(2*s-(m:ℝ)) : ℝ) := by
  have htau : (1 : ℍ) - ((normSq q : ℝ) : ℍ) = ((1-normSq q : ℝ) : ℍ) := by simp
  rw [readout, highest_coefficient, self_mul_star, htau, ← Quaternion.coe_inv]
  simp only [Quaternion.normSq_coe]
  change (((1-normSq q)^2)^s : ℝ) * (((1-normSq q)⁻¹ : ℝ) : ℂ)^m = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, real_power_cancellation m s _ (by linarith)]

/-- The radial exponent (m-3)/2 retains exactly the original cubic diagonal. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.cubic_diagonal
theorem cubic_diagonal (m : ℕ) (q : ℍ) (hq : normSq q < 1) :
    readout m (((m:ℝ)-3)/2) q q = (((1-normSq q)⁻¹)^3 : ℝ) := by
  rw [readout_diagonal m _ q hq]
  apply congrArg (fun x : ℝ => (x : ℂ))
  have hexp : 2 * (((m:ℝ)-3)/2) - (m:ℝ) = -(3:ℝ) := by ring
  rw [hexp]
  simpa only [Nat.cast_ofNat, zpow_neg, zpow_natCast, inv_pow] using
    (Real.rpow_neg_natCast (1-normSq q) 3)

private theorem pairValue_diagonal (m : ℕ) (s a : ℝ) (ha : a < 1) :
    pairValue m s a 1 = (1-a)^(2*s-(m:ℝ)) := by
  change ((1-a)^2)^s * ((((1-a)⁻¹ : ℝ) : ℂ)^m).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact real_power_cancellation m s (1-a) (by linarith)

private theorem pairValue_opposite (m : ℕ) (s a : ℝ) (ha : 0 ≤ a) :
    pairValue m s a 2 = (1+a)^(2*s-(m:ℝ)) := by
  change ((1+a)^2)^s * ((((1+a)⁻¹ : ℝ) : ℂ)^m).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact real_power_cancellation m s (1+a) (by linarith)

private theorem pairValue_phase (m : ℕ) (s a : ℝ) :
    pairValue m s a 3 = (1+a^2)^s * (((1+Complex.I*(a:ℂ))⁻¹)^m).re := by
  simp [pairValue, denominatorTable, cornerTable]

private theorem pairValue_phase_conj (m : ℕ) (s a : ℝ) :
    pairValue m s a 4 = pairValue m s a 3 := by
  have hconj : (1-Complex.I*(a:ℂ))⁻¹ = starRingEnd ℂ ((1+Complex.I*(a:ℂ))⁻¹) := by
    simp [sub_eq_add_neg]
  change (1+a^2)^s * (((1-Complex.I*(a:ℂ))⁻¹)^m).re =
    (1+a^2)^s * (((1+Complex.I*(a:ℂ))⁻¹)^m).re
  rw [hconj, ← map_pow]
  rfl

private theorem pairValue_orthogonal (m : ℕ) (s a : ℝ) :
    pairValue m s a 5 = (1+a^2)^(s-(m:ℝ)) := by
  have hx : 0 < 1+a^2 := by positivity
  change (1+a^2)^s * ((((1+a^2)⁻¹ : ℝ) : ℂ)^m).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Real.rpow_sub hx, Real.rpow_natCast, div_eq_mul_inv, inv_pow]

/-- Exact pair counting from the quaternionic inverse, before any limit or
Taylor expansion. Radius squared is the small scalar variable. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.energy_formula
theorem energy_formula (m : ℕ) (s r : ℝ) (hr : r^2 < 1) :
    energy m s r =
      8*((1-r^2)^(2*s-(m:ℝ)) + (1+r^2)^(2*s-(m:ℝ))) +
      16*(1+(r^2)^2)^s * (((1+Complex.I*((r^2):ℂ))⁻¹)^m).re +
      32*(1+(r^2)^2)^(s-(m:ℝ)) - 64 := by
  rw [energy_pairCount m s r hr, pairValue_phase_conj, pairValue_diagonal m s _ hr,
    pairValue_opposite m s _ (sq_nonneg r), pairValue_phase, pairValue_orthogonal]
  push_cast
  ring

/-- Every test point lies in the SAME noncompact unit ball. -/
-- Review role: BRIDGE | QuaternionicSymmetricPowerDual.probes_inside
theorem probes_inside (r : ℝ) (hr : r^2 < 1) (i : Fin 9) : normSq (probe r i) < 1 := by
  fin_cases i <;> simp [probe, Quaternion.normSq_def', pow_two] <;> nlinarith

/-- A negative value of the calculated energy forbids Gram realizations at
one fixed value vector, with no invariant-line premise. -/
-- Review role: BRIDGE | QuaternionicSymmetricPowerDual.no_gram_of_negative
theorem no_gram_of_negative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (s r : ℝ) (hnegative : energy m s r < 0) (v : Fin 9 → H)
    (hgram : ∀ i j, inner ℝ (v i) (v j) = (readout m s (probe r i) (probe r j)).re) :
    False := by
  have hpos := real_inner_self_nonneg (x := ∑ i, coefficient i • v i)
  rw [sum_inner] at hpos
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hgram,
    ← mul_assoc] at hpos
  change 0 ≤ energy m s r at hpos
  linarith

/-- The finite evaluation is exactly the function whose asymptotic coefficient
was proved by differentiation in the companion calculus module. -/
-- Review role: BRIDGE | QuaternionicSymmetricPowerDual.energy_eq_scalar
theorem energy_eq_scalar (m : ℕ) (s r : ℝ) (hr : r^2 < 1) :
    energy m s r = RadialSymmetricPowerEnergy.scalarEnergy m s (r^2) := by
  rw [energy_formula m s r hr]
  simp only [RadialSymmetricPowerEnergy.scalarEnergy, RadialSymmetricPowerEnergy.radial,
    RadialSymmetricPowerEnergy.phase_neg_nat, Complex.ofReal_pow]

/-- The radius is genuinely chosen inside the unit ball from the proved
negative second-order coefficient, rather than asserted to work uniformly. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.exists_negative_energy
theorem exists_negative_energy (m : ℕ) (s : ℝ)
    (hneg : 32*(s+1)*(s-(m:ℝ)) < 0) :
    ∃ r : ℝ, 0 < r ∧ r^2 < 1 ∧ energy m s r < 0 := by
  obtain ⟨a, ha0, ha1, haneg⟩ := RadialSymmetricPowerEnergy.exists_negative m s hneg
  have hr : (Real.sqrt a)^2 < 1 := by rwa [Real.sq_sqrt (le_of_lt ha0)]
  refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha0, hr, ?_⟩
  rw [energy_eq_scalar m s _ hr, Real.sq_sqrt (le_of_lt ha0)]
  exact haneg

/-- A full Hilbert Gram realization would in particular realize the nine
strictly interior probes with their one fixed value coefficient. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.no_radial_gram
theorem no_radial_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (s : ℝ) (hneg : 32*(s+1)*(s-(m:ℝ)) < 0)
    (v : {q : ℍ // normSq q < 1} → H)
    (hgram : ∀ q w, inner ℝ (v q) (v w) = (readout m s q w).re) : False := by
  obtain ⟨r, _, hr, hnegative⟩ := exists_negative_energy m s hneg
  exact no_gram_of_negative m s r hnegative
    (fun i => v ⟨probe r i, probes_inside r hr i⟩)
    (fun i j => hgram ⟨probe r i, probes_inside r hr i⟩
      ⟨probe r j, probes_inside r hr j⟩)

/-- Every unweighted positive symmetric power of this noncompact inverse fails. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.no_unweighted_gram
theorem no_unweighted_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (hm : 0 < m) (v : {q : ℍ // normSq q < 1} → H)
    (hgram : ∀ q w, inner ℝ (v q) (v w) = (readout m 0 q w).re) : False := by
  apply no_radial_gram m 0 _ v hgram
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  nlinarith

/-- Even allowing the radial correction that preserves the cubic diagonal,
every symmetric degree above one fails this necessary Gram test. -/
-- Review role: MAIN | QuaternionicSymmetricPowerDual.no_cubic_diagonal_gram
theorem no_cubic_diagonal_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (hm : 1 < m) (v : {q : ℍ // normSq q < 1} → H)
    (hgram : ∀ q w, inner ℝ (v q) (v w) =
      (readout m (((m:ℝ)-3)/2) q w).re) : False := by
  apply no_radial_gram m (((m:ℝ)-3)/2) _ v hgram
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < ((m:ℝ)-1)*((m:ℝ)+3) := mul_pos (by linarith) (by linarith)
  nlinarith

end Drk.FPL.QuaternionicSymmetricPowerDual
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
