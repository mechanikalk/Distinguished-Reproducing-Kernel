import Drk.Papers.NoFreeParameters.ActualKernelTriplePhase

/-!
Local unitary-frame Chern coefficients of the same signed degree-three
kernel. The coefficient formula is
  A(z)[v] = -3/(2 B) (z^* v - v^* z),  B = 1 ± |z|^2.
It is evaluated from the actual Hermitian pairing and unit-anchor norm;
it is not defined by the angular value we aim to calculate.

For the actual produced half-radius marker and its input-phase velocity,
this coefficient has imaginary part -3/5 (compact) or -1 (noncompact).
The already calculated logarithmic normalized-triple derivative is exactly
that value. The kernel, radius, and phase parameter retain their original
normalizations. This module identifies local formulas and their first jet;
it constructs no global line bundle and proves no H/O necessity statement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualKernelChernJet

open KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualKernelTriplePhase

/-- The unchanged compact/noncompact diagonal denominator. -/
-- Review role: SUPPORT | ActualKernelChernJet.diagonalBase
def diagonalBase (compact : Bool) (z : Vec) : ℝ :=
  if compact then 1 + ∑ i, Complex.normSq (z i) else 1 - ∑ i, Complex.normSq (z i)

/-- The local unitary-frame coefficient obtained from the kernel-line
potential -log K(z,z); overlap is linear in its first argument. -/
-- Review role: SUPPORT | ActualKernelChernJet.unitaryConnection
def unitaryConnection (compact : Bool) (z v : Vec) : ℂ :=
  ((-3 / (2 * diagonalBase compact z) : ℝ) : ℂ) * (overlap v z - overlap z v)

private theorem overlap_swap (z v : Vec) : overlap z v = star (overlap v z) := by
  simp [overlap, mul_comm]

/-- The full local coefficient is imaginary and reads the same Hermitian
contact pairing, with the diagonal denominator kept exactly. -/
-- Review role: BRIDGE | ActualKernelChernJet.unitaryConnection_formula
theorem unitaryConnection_formula (compact : Bool) (z v : Vec) :
    unitaryConnection compact z v =
      ((-3 * (overlap v z).im / diagonalBase compact z : ℝ) : ℂ) * Complex.I := by
  rw [unitaryConnection, overlap_swap z v]
  have hsub : overlap v z - star (overlap v z) =
      ((2 * (overlap v z).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [hsub, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring

private theorem overlap_smul_pair (a b : ℂ) (u v : Vec) :
    overlap (a • u) (b • v) = a * star b * overlap u v := by
  simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, StarMul.star_mul]
  ring

/-- At a half-radius unit anchor the denominator is 5/4 or 3/4, independent
of coordinate choices and of which actual admitted state supplied the anchor. -/
-- Review role: BRIDGE | ActualKernelChernJet.half_unit_diagonalBase
theorem half_unit_diagonalBase (compact : Bool) {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) :
    diagonalBase compact ((1 / 2 : ℂ) • q) = if compact then 5 / 4 else 3 / 4 := by
  have hn : ∑ i, Complex.normSq (((1 / 2 : ℂ) • q) i) = 1 / 4 := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    norm_num [map_div₀]
    simp only [Fin.sum_univ_two] at hq
    nlinarith
  cases compact <;> simp only [diagonalBase, Bool.false_eq_true, ↓reduceIte, hn] <;> norm_num

/-- The angular evaluation follows from the Hermitian pairing and the
unit norm, rather than an imposed phase or connection normalization. -/
-- Review role: MAIN | ActualKernelChernJet.half_unit_angular_connection
theorem half_unit_angular_connection (compact : Bool) {q : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) :
    unitaryConnection compact ((1 / 2 : ℂ) • q) (Complex.I • ((1 / 2 : ℂ) • q)) =
      ((-3 / (4 + (if compact then 1 else -1)) : ℝ) : ℂ) * Complex.I := by
  have hu : overlap q q = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hq
    simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h
  have hp : overlap (Complex.I • ((1 / 2 : ℂ) • q)) ((1 / 2 : ℂ) • q) =
      Complex.I / 4 := by
    rw [smul_smul, overlap_smul_pair, hu]
    norm_num
    ring
  rw [unitaryConnection_formula, hp, half_unit_diagonalBase compact hq]
  cases compact <;> norm_num

/-- The actual output marker is precisely such a half-radius unit anchor. -/
-- Review role: MAIN | ActualKernelChernJet.actual_angular_connection
theorem actual_angular_connection {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (unitaryConnection compact (halfAnchor s) (Complex.I • halfAnchor s)).im =
      if compact then (-3 / 5 : ℝ) else -1 := by
  change (unitaryConnection compact ((1 / 2 : ℂ) • producedAnchor s)
    (Complex.I • ((1 / 2 : ℂ) • producedAnchor s))).im = _
  rw [half_unit_angular_connection compact (producedAnchor_normSq hs)]
  cases compact <;> norm_num

/-- The connection evaluation is the first jet of the same actual produced
normalized triple. No global holonomy identification is asserted. -/
-- Review role: MAIN | ActualKernelChernJet.actualTriple_connection_derivative
theorem actualTriple_connection_derivative {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t => (Complex.log (actualTriple s t)).im)
      (unitaryConnection compact (halfAnchor s) (Complex.I • halfAnchor s)).im 0 := by
  rw [actual_angular_connection hs]
  exact actualTriple_log_phase_derivative hs

/-- The calculated local coefficient is nonzero for each actual admitted
event, on both faces of the same kernel construction. -/
-- Review role: MAIN | ActualKernelChernJet.actual_angular_connection_nonzero
theorem actual_angular_connection_nonzero {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (unitaryConnection compact (halfAnchor s) (Complex.I • halfAnchor s)).im ≠ 0 := by
  rw [actual_angular_connection hs]
  cases compact <;> norm_num

end Drk.FPL.ActualKernelChernJet
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
