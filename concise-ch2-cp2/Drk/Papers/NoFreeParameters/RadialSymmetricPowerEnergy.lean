import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
The actual scalar energy of the nine-probe symmetric-power inverse test.
The pair-count/kernel identification is supplied in the companion module;
here the second-order coefficient is derived by differentiation, not assumed
as a Taylor premise. Real radial exponents remain explicit parameters.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RadialSymmetricPowerEnergy
open Filter Topology

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.phase
def phase (k : ℤ) (a : ℝ) : ℝ := ((1 + Complex.I * (a : ℂ)) ^ k).re

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.phasePrime
def phasePrime (k : ℤ) (a : ℝ) : ℝ :=
  ((k : ℂ) * (1 + Complex.I * (a : ℂ)) ^ (k - 1) * Complex.I).re

private theorem base_ne_zero (a : ℝ) : (1 + Complex.I * (a : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.phase_deriv
theorem phase_deriv (k : ℤ) (a : ℝ) : HasDerivAt (phase k) (phasePrime k a) a := by
  have h := (hasDerivAt_zpow k (1 + Complex.I * (a : ℂ))
    (Or.inl (base_ne_zero a))).comp (a : ℂ)
      (((hasDerivAt_id (a : ℂ)).const_mul Complex.I).const_add 1)
  simpa [phase, phasePrime] using h.real_of_complex

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.phasePrime_deriv_zero
theorem phasePrime_deriv_zero (k : ℤ) :
    HasDerivAt (phasePrime k) (-(k : ℝ) * ((k : ℝ) - 1)) 0 := by
  have h := ((hasDerivAt_zpow (k - 1) (1 + Complex.I * (0 : ℂ))
    (Or.inl (by norm_num))).comp (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).const_add 1)).const_mul (k : ℂ)
  have h' := h.mul_const Complex.I
  convert h'.real_of_complex using 1
  simp [Complex.mul_re, Complex.mul_im]

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.radial
def radial (s a : ℝ) : ℝ := (1 + a ^ 2) ^ s

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.radialPrime
def radialPrime (s a : ℝ) : ℝ := 2 * a * s * (1 + a ^ 2) ^ (s - 1)

private theorem radial_base_pos (a : ℝ) : 0 < 1 + a ^ 2 := by positivity

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.radial_deriv
theorem radial_deriv (s a : ℝ) : HasDerivAt (radial s) (radialPrime s a) a := by
  convert (((hasDerivAt_id a).pow 2).const_add 1).rpow_const
    (p := s) (Or.inl (ne_of_gt (radial_base_pos a))) using 1
  simp [radialPrime]

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.radialPrime_deriv_zero
theorem radialPrime_deriv_zero (s : ℝ) : HasDerivAt (radialPrime s) (2 * s) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const s).mul
    (radial_deriv (s - 1) 0)
  simpa [radialPrime, radial] using h

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.scalarEnergy
def scalarEnergy (m : ℕ) (s a : ℝ) : ℝ :=
  8 * ((1 - a) ^ (2 * s - (m : ℝ)) + (1 + a) ^ (2 * s - (m : ℝ))) +
    16 * radial s a * phase (-(m : ℤ)) a + 32 * radial (s - (m : ℝ)) a - 64

-- Review role: SUPPORT | RadialSymmetricPowerEnergy.energyPrime
def energyPrime (m : ℕ) (s a : ℝ) : ℝ :=
  8 * (-(2 * s - (m : ℝ)) * (1 - a) ^ (2 * s - (m : ℝ) - 1) +
    (2 * s - (m : ℝ)) * (1 + a) ^ (2 * s - (m : ℝ) - 1)) +
  16 * (radialPrime s a * phase (-(m : ℤ)) a +
    radial s a * phasePrime (-(m : ℤ)) a) + 32 * radialPrime (s - (m : ℝ)) a

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.scalarEnergy_zero
theorem scalarEnergy_zero (m : ℕ) (s : ℝ) : scalarEnergy m s 0 = 0 := by
  norm_num [scalarEnergy, radial, phase]

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.energyPrime_zero
theorem energyPrime_zero (m : ℕ) (s : ℝ) : energyPrime m s 0 = 0 := by
  simp [energyPrime, radialPrime, radial, phase, phasePrime, Complex.mul_re]

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.scalarEnergy_deriv
theorem scalarEnergy_deriv (m : ℕ) (s a : ℝ) (ha : |a| < 1) :
    HasDerivAt (scalarEnergy m s) (energyPrime m s a) a := by
  have hma : 0 < 1 - a := by have := (abs_lt.mp ha).2; linarith
  have hpa : 0 < 1 + a := by have := (abs_lt.mp ha).1; linarith
  have hm := ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)).rpow_const
    (p := 2 * s - (m : ℝ)) (Or.inl (ne_of_gt hma))
  have hp := ((hasDerivAt_id a).const_add 1).rpow_const
    (p := 2 * s - (m : ℝ)) (Or.inl (ne_of_gt hpa))
  have h := ((((hm.add hp).const_mul 8).add
    (((radial_deriv s a).mul (phase_deriv (-(m : ℤ)) a)).const_mul 16)).add
    ((radial_deriv (s - (m : ℝ)) a).const_mul 32)).sub_const 64
  convert h using 1
  · funext x
    dsimp [scalarEnergy]
    ring
  · dsimp [energyPrime]
    ring

-- Review role: MAIN | RadialSymmetricPowerEnergy.energyPrime_deriv_zero
theorem energyPrime_deriv_zero (m : ℕ) (s : ℝ) :
    HasDerivAt (energyPrime m s) (64 * (s + 1) * (s - (m : ℝ))) 0 := by
  have hm := (((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id 0)).rpow_const
    (p := 2 * s - (m : ℝ) - 1) (Or.inl (by norm_num))).const_mul
      (-(2 * s - (m : ℝ)))
  have hp := (((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
    (p := 2 * s - (m : ℝ) - 1) (Or.inl (by norm_num))).const_mul
      (2 * s - (m : ℝ))
  have hb := ((radialPrime_deriv_zero s).mul (phase_deriv (-(m : ℤ)) 0)).add
    ((radial_deriv s 0).mul (phasePrime_deriv_zero (-(m : ℤ))))
  have h := (((hm.add hp).const_mul 8).add (hb.const_mul 16)).add
    ((radialPrime_deriv_zero (s - (m : ℝ))).const_mul 32)
  convert h using 1
  simp [radialPrime, radial, phase, phasePrime, Complex.mul_re]
  ring

-- Review role: MAIN | RadialSymmetricPowerEnergy.energy_ratio_tendsto
theorem energy_ratio_tendsto (m : ℕ) (s : ℝ) :
    Tendsto (fun a => scalarEnergy m s a / a ^ 2) (𝓝[≠] 0)
      (𝓝 (32 * (s + 1) * (s - (m : ℝ)))) := by
  have he : ∀ᶠ a in 𝓝 (0 : ℝ), HasDerivAt (scalarEnergy m s) (energyPrime m s a) a := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact scalarEnergy_deriv m s a (abs_lt.mpr ha)
  have hd : Tendsto (fun a => energyPrime m s a / (2 * a)) (𝓝[≠] 0)
      (𝓝 (32 * (s + 1) * (s - (m : ℝ)))) := by
    have h := (energyPrime_deriv_zero m s).tendsto_slope_zero.div_const 2
    convert h using 1
    · funext a
      simp only [zero_add, energyPrime_zero, sub_zero, smul_eq_mul, div_eq_mul_inv,
        mul_inv_rev]
      ring
    · congr 1
      ring
  have hsq : ∀ᶠ a in 𝓝[≠] (0 : ℝ), HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by
    exact Filter.Eventually.of_forall (fun a => by simpa using (hasDerivAt_id a).pow 2)
  have hn : ∀ᶠ a in 𝓝[≠] (0 : ℝ), 2 * a ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ (0 : ℝ) := by simpa using ha
    exact mul_ne_zero (by norm_num) ha0
  have hz : Tendsto (scalarEnergy m s) (𝓝[≠] 0) (𝓝 0) := by
    have h := (scalarEnergy_deriv m s 0 (by norm_num)).continuousAt.tendsto
    simpa only [scalarEnergy_zero] using h.mono_left nhdsWithin_le_nhds
  have hsz : Tendsto (fun a : ℝ => a ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE (he.filter_mono nhdsWithin_le_nhds)
    hsq hn hz hsz hd

-- Review role: BRIDGE | RadialSymmetricPowerEnergy.phase_neg_nat
theorem phase_neg_nat (m : ℕ) (a : ℝ) :
    phase (-(m : ℤ)) a = (((1 + Complex.I * (a : ℂ))⁻¹) ^ m).re := by
  simp [phase, zpow_neg, inv_pow]

/-- A negative calculated second-order coefficient yields a genuinely
interior radius parameter. No fixed probe radius is asserted for all degrees. -/
-- Review role: MAIN | RadialSymmetricPowerEnergy.exists_negative
theorem exists_negative (m : ℕ) (s : ℝ)
    (hneg : 32 * (s + 1) * (s - (m : ℝ)) < 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ scalarEnergy m s a < 0 := by
  have h := (energy_ratio_tendsto m s).mono_left (nhdsGT_le_nhdsNE 0)
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), scalarEnergy m s a / a ^ 2 < 0 :=
    h.eventually (gt_mem_nhds hneg)
  have hi : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ⟨ha, hlt⟩, hval⟩ := ((hpos.and hi).and he).exists
  refine ⟨a, ha, hlt, ?_⟩
  have hp : 0 < a ^ 2 := sq_pos_of_pos ha
  have hn := (div_lt_iff₀ hp).mp hval
  simpa using hn

/-- Without radial correction, every positive symmetric degree fails. -/
-- Review role: MAIN | RadialSymmetricPowerEnergy.exists_negative_unweighted
theorem exists_negative_unweighted (m : ℕ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ scalarEnergy m 0 a < 0 := by
  apply exists_negative
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- Keeping the cubic diagonal forces the radial exponent below. Its
negative coefficient excludes every degree above one. -/
-- Review role: MAIN | RadialSymmetricPowerEnergy.exists_negative_cubic
theorem exists_negative_cubic (m : ℕ) (hm : 1 < m) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ scalarEnergy m (((m : ℝ) - 3) / 2) a < 0 := by
  apply exists_negative
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have h : 0 < ((m : ℝ) - 1) * ((m : ℝ) + 3) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

end Drk.FPL.RadialSymmetricPowerEnergy
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
