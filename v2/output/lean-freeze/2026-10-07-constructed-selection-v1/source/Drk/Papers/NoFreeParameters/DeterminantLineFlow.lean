import Drk.Papers.NoFreeParameters.TraceReturn
import Drk.Papers.NoFreeParameters.IntrinsicDeterminantLine
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Compute the diagonal stabilizer flow and its induced determinant character in
every finite complex dimension. Opposite determinant characters cancel without
selecting a dimension. Fixing the determinant representative is stronger: for
this actual matrix curve it is exactly the vanishing of the sum of the rates.

These are intrinsic line/tangent calculations for a specified stabilizer action.
They do not assert that every such curve realizes the full DRK whole-state datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.DeterminantLineFlow

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

/-- Unit phase at a real rate; time is not renormalized after evaluation. -/
-- Review role: SUPPORT | DeterminantLineFlow.phase
def phase (a t : ℝ) : ℂ := Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)

private theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]
private theorem phase_at_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]
private theorem phase_ne_zero (a t : ℝ) : phase a t ≠ 0 := Complex.exp_ne_zero _

private theorem phase_add (a b t : ℝ) : phase (a + b) t = phase a t * phase b t := by
  simp [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_neg (a t : ℝ) : phase (-a) t = (phase a t)⁻¹ := by
  simp [phase, Complex.exp_neg]

private theorem phase_sum {ι : Type*} (s : Finset ι) (b : ι → ℝ) (t : ℝ) :
    phase (∑ j ∈ s, b j) t = ∏ j ∈ s, phase (b j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert j s hj ih => simp [hj, phase_add, ih]

private theorem phase_hasDerivAt (a : ℝ) :
    HasDerivAt (phase a) ((a : ℂ) * Complex.I) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I))
      ((a : ℂ) * Complex.I) 0 := by
    simpa using ((ht.mul_const (a : ℂ)).mul_const Complex.I).cexp
  convert hd using 1
  funext t
  simp [phase, Complex.ofReal_mul]

private theorem phase_star_mul (a t : ℝ) : star (phase a t) * phase a t = 1 := by
  have hn : ‖phase a t‖ = 1 := Complex.norm_exp_ofReal_mul_I (t * a)
  change starRingEnd ℂ _ * _ = 1
  rw [Complex.conj_mul', hn]
  norm_num

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive block of the determinant-one ambient stabilizer. -/
-- Review role: SUPPORT | DeterminantLineFlow.coordinateFlow
def coordinateFlow (b : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun j => phase (b j) t)

/-- The distinguished-line rate is minus the sum of the other rates. -/
-- Review role: SUPPORT | DeterminantLineFlow.lineFlow
def lineFlow (b : n → ℝ) (t : ℝ) : ℂ := phase (-(∑ j, b j)) t

/-- Induced action on Hom(line, quotient): each quotient rate subtracts the
distinguished-line rate. The inverse line factor is part of the action. -/
-- Review role: SUPPORT | DeterminantLineFlow.tangentFlow
def tangentFlow (b : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  (lineFlow b t)⁻¹ • coordinateFlow b t

-- Review role: SUPPORT | DeterminantLineFlow.generator
def generator (b : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun j => ((b j + ∑ k, b k : ℝ) : ℂ) * Complex.I)

/-- The quotient block's determinant has the sum of its phase rates. -/
-- Review role: SUPPORT | DeterminantLineFlow.coordinate_determinant
theorem coordinate_determinant (b : n → ℝ) (t : ℝ) :
    (coordinateFlow b t).det = phase (∑ j, b j) t := by
  rw [coordinateFlow, Matrix.det_diagonal]
  exact (phase_sum Finset.univ b t).symm

/-- Ambient determinant balance is computed from the same two blocks. -/
-- Review role: SUPPORT | DeterminantLineFlow.ambient_determinant_balance
theorem ambient_determinant_balance (b : n → ℝ) (t : ℝ) :
    (coordinateFlow b t).det * lineFlow b t = 1 := by
  rw [coordinate_determinant, lineFlow, phase_neg]
  exact mul_inv_cancel₀ (phase_ne_zero _ _)

/-- The induced tangent rate in direction j is b_j + sum b. -/
-- Review role: BRIDGE | DeterminantLineFlow.tangent_diagonal
theorem tangent_diagonal (b : n → ℝ) (t : ℝ) :
    tangentFlow b t = Matrix.diagonal (fun j => phase (b j + ∑ k, b k) t) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [tangentFlow, coordinateFlow, lineFlow, phase_neg, phase_add, mul_comm]
  · simp [tangentFlow, coordinateFlow, hij]

omit [DecidableEq n] in
private theorem sum_tangent_rates (b : n → ℝ) :
    (∑ j, (b j + ∑ k, b k)) = (Fintype.card n + 1 : ℝ) * ∑ j, b j := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The intrinsic determinant character is exp(i t (n+1) sum b), with no
restriction to dimension two. -/
-- Review role: BRIDGE | DeterminantLineFlow.tangent_determinant
theorem tangent_determinant (b : n → ℝ) (t : ℝ) :
    (tangentFlow b t).det = phase ((Fintype.card n + 1 : ℝ) * ∑ j, b j) t := by
  rw [tangent_diagonal, Matrix.det_diagonal, ← phase_sum Finset.univ]
  rw [sum_tangent_rates]

/-- The computed two-block curve has determinant one on the ambient carrier. -/
-- Review role: BRIDGE | DeterminantLineFlow.intrinsic_carrier_determinant
theorem intrinsic_carrier_determinant (b : n → ℝ) (t : ℝ) :
    (IntrinsicDeterminantLine.carrier (coordinateFlow b t) (lineFlow b t)).det = 1 := by
  rw [IntrinsicDeterminantLine.carrier_det]
  exact ambient_determinant_balance b t

/-- The matrix calculation is exactly the intrinsic tangent determinant
character, not a separately assigned phase. -/
-- Review role: BRIDGE | DeterminantLineFlow.intrinsic_character
theorem intrinsic_character (b : n → ℝ) (t : ℝ) :
    IntrinsicDeterminantLine.character (coordinateFlow b t) (lineFlow b t) =
      phase ((Fintype.card n + 1 : ℝ) * ∑ j, b j) t := tangent_determinant b t

/-- A central tangent rotation at rate r has determinant rate n*r. The
different weight n+1 above is measured against the ambient line rate. -/
-- Review role: SUPPORT | DeterminantLineFlow.central_rotation_determinant
theorem central_rotation_determinant (r t : ℝ) :
    (phase r t • (1 : Matrix n n ℂ)).det = phase ((Fintype.card n : ℝ) * r) t := by
  have h : phase r t • (1 : Matrix n n ℂ) = coordinateFlow (fun _ : n => r) t := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [coordinateFlow]
    · simp [coordinateFlow, hij]
  rw [h, coordinate_determinant]
  simp [nsmul_eq_mul]

/-- The full matrix derivative is the diagonal infinitesimal tangent action. -/
-- Review role: BRIDGE | DeterminantLineFlow.tangent_hasDerivAt
theorem tangent_hasDerivAt (b : n → ℝ) : HasDerivAt (tangentFlow b) (generator b) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hij : i = j
  · subst j
    simpa only [tangent_diagonal, generator, Matrix.diagonal_apply_eq] using
      phase_hasDerivAt (b i + ∑ k, b k)
  · simpa only [tangent_diagonal, generator, Matrix.diagonal_apply_ne _ hij] using
      hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- Trace is the dimension-dependent sum of the same tangent rates. -/
-- Review role: SUPPORT | DeterminantLineFlow.generator_trace
theorem generator_trace (b : n → ℝ) :
    (generator b).trace = (((Fintype.card n + 1 : ℝ) * ∑ j, b j : ℝ) : ℂ) * Complex.I := by
  simp only [generator, Matrix.trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [sum_tangent_rates]

/-- Fixing the determinant representative for the entire curve is exactly
trace balance, equivalently sum b=0. No dimension restriction is introduced. -/
-- Review role: BRIDGE | DeterminantLineFlow.determinant_one_iff_sum_zero
theorem determinant_one_iff_sum_zero (b : n → ℝ) :
    (∀ t : ℝ, (tangentFlow b t).det = 1) ↔ ∑ j, b j = 0 := by
  constructor
  · intro h
    have hz : tangentFlow b 0 = 1 := by
      ext i j
      simp [tangent_diagonal, phase_at_zero, Matrix.one_apply]
    have ht := TraceReturn.trace_zero_of_determinant_one _ _ hz (tangent_hasDerivAt b)
      (Eventually.of_forall h)
    rw [generator_trace] at ht
    have hc : (((Fintype.card n + 1 : ℝ) * ∑ j, b j : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp ht).resolve_right Complex.I_ne_zero
    have hr : (Fintype.card n + 1 : ℝ) * ∑ j, b j = 0 := by exact_mod_cast hc
    exact (mul_eq_zero.mp hr).resolve_left (by positivity)
  · intro h t
    simp [tangent_determinant, h, phase_zero]

/-- Fixing a nonzero representative on either signed intrinsic line for
every time is exactly trace balance for the same computed stabilizer curve. -/
-- Review role: BRIDGE | DeterminantLineFlow.exact_signed_return_iff_sum_zero
theorem exact_signed_return_iff_sum_zero (compact : Bool) (b : n → ℝ)
    (Ω : ℂ) (hΩ : Ω ≠ 0) :
    (∀ t : ℝ, IntrinsicDeterminantLine.signedCharacter compact
      (coordinateFlow b t) (lineFlow b t) * Ω = Ω) ↔ ∑ j, b j = 0 := by
  rw [← determinant_one_iff_sum_zero b]
  apply forall_congr'
  intro t
  exact IntrinsicDeterminantLine.exact_signed_return_iff compact _ _ Ω hΩ

/-- The opposite character on the dual line cancels the determinant
character in every dimension, even when neither individual factor is one. -/
-- Review role: SUPPORT | DeterminantLineFlow.dual_character_cancel
theorem dual_character_cancel (b : n → ℝ) (t : ℝ) :
    (tangentFlow b t).det *
      phase (-((Fintype.card n + 1 : ℝ) * ∑ j, b j)) t = 1 := by
  rw [tangent_determinant, phase_neg]
  exact mul_inv_cancel₀ (phase_ne_zero _ _)

/-- A common phase character also cancels with its conjugate in a Hermitian
kernel pairing. This does not fix the unpaired determinant representative. -/
-- Review role: SUPPORT | DeterminantLineFlow.hermitian_character_cancel
theorem hermitian_character_cancel (b : n → ℝ) (t : ℝ) :
    star ((tangentFlow b t).det) * (tangentFlow b t).det = 1 := by
  rw [tangent_determinant]
  exact phase_star_mul _ _

/-- The induced diagonal unit phases preserve the full Hermitian pairing,
with every coordinate retained. -/
-- Review role: SUPPORT | DeterminantLineFlow.tangent_pairing
theorem tangent_pairing (b : n → ℝ) (t : ℝ) (z w : n → ℂ) :
    (∑ j, star ((tangentFlow b t).mulVec w j) * (tangentFlow b t).mulVec z j) =
      ∑ j, star (w j) * z j := by
  rw [tangent_diagonal]
  simp only [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro j _
  rw [StarMul.star_mul]
  calc
    _ = (star (phase (b j + ∑ k, b k) t) * phase (b j + ∑ k, b k) t) *
        (star (w j) * z j) := by ring
    _ = star (w j) * z j := by rw [phase_star_mul, one_mul]

/-- Any fixed scalar readout of that pairing, including the canonical ball
kernel's power-law expression, is invariant under this simultaneous action on
both arguments. No scalar repair is applied. -/
-- Review role: DIAGNOSTIC | DeterminantLineFlow.tangent_kernel_readout
theorem tangent_kernel_readout (b : n → ℝ) (t : ℝ) (z w : n → ℂ)
    (readout : ℂ → ℂ) :
    readout (∑ j, star ((tangentFlow b t).mulVec w j) * (tangentFlow b t).mulVec z j) =
      readout (∑ j, star (w j) * z j) := by rw [tangent_pairing]

/-- Balanced rates in two coordinates, with all further coordinates retained. -/
-- Review role: SUPPORT | DeterminantLineFlow.balancedRates
def balancedRates (m : ℕ) : Fin (m + 2) → ℝ := fun j =>
  if j = 0 then 1 else if j = 1 then -1 else 0

-- Review role: SUPPORT | DeterminantLineFlow.balancedRates_sum
theorem balancedRates_sum (m : ℕ) : ∑ j, balancedRates m j = 0 := by
  have htail (i : Fin m) : (i.succ.succ : Fin (m + 2)) ≠ 1 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_one] at hh
    omega
  simp [balancedRates, Fin.sum_univ_succ, htail]

/-- Nontrivial determinant-one motion exists in every dimension at least
two for this stabilizer construction; this is not a full DRK realization. -/
-- Review role: DIAGNOSTIC | DeterminantLineFlow.balanced_determinant
theorem balanced_determinant (m : ℕ) (t : ℝ) :
    (tangentFlow (balancedRates m) t).det = 1 :=
  (determinant_one_iff_sum_zero _).mpr (balancedRates_sum m) t

/-- The two active entries are exp(it), exp(-it); every additional entry is
one. No coordinate is removed or absorbed by normalization. -/
-- Review role: SUPPORT | DeterminantLineFlow.balanced_diagonal
theorem balanced_diagonal (m : ℕ) (t : ℝ) :
    tangentFlow (balancedRates m) t = Matrix.diagonal (fun j : Fin (m + 2) =>
      if j = 0 then phase 1 t else if j = 1 then phase (-1) t else 1) := by
  rw [tangent_diagonal, balancedRates_sum]
  congr 1
  funext j
  by_cases h0 : j = 0
  · simp [balancedRates, h0]
  · by_cases h1 : j = 1
    · simp [balancedRates, h1]
    · simp [balancedRates, h0, h1, phase_zero]

/-- The determinant-one family is not the identity family. -/
-- Review role: DIAGNOSTIC | DeterminantLineFlow.balanced_nontrivial
theorem balanced_nontrivial (m : ℕ) :
    tangentFlow (balancedRates m) Real.pi ≠ 1 := by
  intro h
  have hh := congrArg (fun A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ => A 0 0) h
  simp [balanced_diagonal, phase, Complex.exp_pi_mul_I] at hh
  norm_num at hh

end Drk.FPL.DeterminantLineFlow
