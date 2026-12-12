import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

namespace CompactDualSpectrum

/-- The dyadic lattice sign changes the coefficients by this Mellin
factor when the common sampling scale is 2x. Its modulus argument
excludes zeros at every candidate nontrivial Gaussian zeta zero. -/
theorem ramifiedMellin_multiplier_ne_zero {s : ℂ} (hs : s.re < 1) :
    (2 : ℂ) ^ (1-s) - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro heq
  have hr : 1 < ‖(2 : ℂ)^(1-s)‖ := by
    have hn := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) (1-s)
    rw [Complex.ofReal_ofNat] at hn
    rw [hn]
    apply Real.one_lt_rpow (by norm_num)
    simpa using sub_pos.mpr hs
  rw [heq, norm_one] at hr
  exact lt_irrefl _ hr

/-- Every interior zero retains its complete analytic multiplicity under
the raw parity transformation of the ideal lattice. -/
theorem ramifiedMellin_preserves_order {s : ℂ} (hs : s.re < 1) (Z : ℂ → ℂ)
    (hZ : AnalyticAt ℂ Z s) :
    analyticOrderAt (fun z ↦ ((2 : ℂ)^(1-z)-1)*Z z) s = analyticOrderAt Z s := by
  let m := fun z : ℂ ↦ (2 : ℂ)^(1-z)-1
  have h : Differentiable ℂ m := by
    intro z
    unfold m
    fun_prop (disch := norm_num)
  have hm : AnalyticAt ℂ m s := h.analyticAt s
  change analyticOrderAt (m * Z) s = _
  rw [analyticOrderAt_mul hm hZ, hm.analyticOrderAt_eq_zero.mpr (ramifiedMellin_multiplier_ne_zero hs),
    zero_add]

/-- A zero of any finite positive order yields exactly a simple pole after
inverting the logged, parity-signed lattice profile. -/
theorem ramifiedMellin_inverse_simple_pole {s : ℂ} (hs : s.re < 1) (Z : ℂ → ℂ)
    (hZ : AnalyticAt ℂ Z s) (n : ℕ) (hzero : analyticOrderAt Z s = n + 1) :
    meromorphicOrderAt
      (fun z ↦ -deriv (fun w ↦ ((2 : ℂ)^(1-w)-1)*Z w) z / Z z) s = -1 := by
  let F := fun w : ℂ ↦ ((2 : ℂ)^(1-w)-1)*Z w
  have hm : Differentiable ℂ (fun w : ℂ ↦ (2 : ℂ)^(1-w)-1) := by
    intro z
    fun_prop (disch := norm_num)
  have hF : AnalyticAt ℂ F s := (hm.analyticAt s).mul hZ
  have horder : analyticOrderAt (deriv F) s = n :=
    analyticOrderAt_deriv_of_pos hF ((ramifiedMellin_preserves_order hs Z hZ).trans hzero)
  change meromorphicOrderAt ((-deriv F) / Z) s = _
  rw [meromorphicOrderAt_div (hF.deriv.neg.meromorphicAt) hZ.meromorphicAt,
    hF.deriv.neg.meromorphicOrderAt_eq, analyticOrderAt_neg, horder,
    hZ.meromorphicOrderAt_eq, hzero]
  change ((n : ℤ) : WithTop ℤ) - ((n + 1 : ℕ) : ℤ) = -1
  change ((↑((n : ℤ) - (n+1 : ℕ)) : WithTop ℤ)) = ↑(-1 : ℤ)
  congr 1
  omega


open Filter
open scoped Topology

/-- Multiplying the logarithmic derivative by the local coordinate extracts
the entire finite zero multiplicity from the analytic factorization. -/
theorem tendsto_logDeriv_of_finite_order {s : ℂ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F s)
    (k : ℕ) (hk : analyticOrderAt F s = k) :
    Tendsto (fun z ↦ (z-s)*logDeriv F z) (𝓝[≠] s) (𝓝 (k : ℂ)) := by
  obtain ⟨G, hGa, hG0, hloc⟩ := hF.analyticOrderAt_eq_natCast.mp hk
  have e : F =ᶠ[𝓝 s] fun z ↦ (z-s)^k * G z := by simpa [smul_eq_mul] using hloc
  have hGlog : ContinuousAt (logDeriv G) s := hGa.deriv.continuousAt.div hGa.continuousAt hG0
  have hc : ContinuousAt (fun z : ℂ ↦ (k : ℂ)+(z-s)*logDeriv G z) s :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hGlog)
  have hlim : Tendsto (fun z : ℂ ↦ (k : ℂ)+(z-s)*logDeriv G z) (𝓝[≠] s) (𝓝 (k : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, e.deriv.filter_mono nhdsWithin_le_nhds,
    hGa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hGa.continuousAt.eventually_ne hG0).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := s) (s := ({s} : Set ℂ)ᶜ)] with z h1 h2 h3 h4 h5
  have hne : z - s ≠ 0 := sub_ne_zero.mpr h5
  have hlo : logDeriv F z = logDeriv (fun w ↦ (w-s)^k * G w) z := by
    simp only [logDeriv_apply, h1, h2]
  rw [hlo, logDeriv_mul (f := fun w : ℂ ↦ (w-s)^k) (g := G) z (pow_ne_zero k hne) h4 (by fun_prop) h3.differentiableAt]
  have hp : logDeriv (fun w ↦ (w-s)^k) z = k/(z-s) := by
    change logDeriv ((fun w : ℂ ↦ w^k) ∘ (fun w : ℂ ↦ w-s)) z = _
    rw [logDeriv_comp (f := fun w : ℂ ↦ w^k) (g := fun w : ℂ ↦ w-s) (by fun_prop) (by fun_prop), logDeriv_pow]
    simp
  rw [hp]
  field_simp [hne]

/-- The residue of the once-inverted checkerboard is minus its nonvanishing
Mellin multiplier times the multiplicity of the Gaussian zero. -/
theorem ramifiedMellin_inverse_residue {s : ℂ} (hs : s.re < 1) (Z : ℂ → ℂ)
    (hZ : AnalyticAt ℂ Z s) (k : ℕ) (hk : analyticOrderAt Z s = k) :
    Tendsto (fun z ↦ (z-s) * (-deriv (fun w ↦ ((2 : ℂ)^(1-w)-1)*Z w) z / Z z))
      (𝓝[≠] s) (𝓝 (-((2 : ℂ)^(1-s)-1) * k)) := by
  let m := fun w : ℂ ↦ (2 : ℂ)^(1-w)-1
  let F := fun w ↦ m w * Z w
  have hm : Differentiable ℂ m := by intro z; unfold m; fun_prop (disch := norm_num)
  have hm0 : m s ≠ 0 := ramifiedMellin_multiplier_ne_zero hs
  have hf : AnalyticAt ℂ F s := (hm.analyticAt s).mul hZ
  have hr := tendsto_logDeriv_of_finite_order hf k ((ramifiedMellin_preserves_order hs Z hZ).trans hk)
  have hmLim : Tendsto (fun z ↦ -m z) (𝓝[≠] s) (𝓝 (-m s)) :=
    (hm.continuous.continuousAt (x := s)).tendsto.neg.mono_left nhdsWithin_le_nhds
  have hc := hmLim.mul hr
  apply hc.congr'
  filter_upwards [(hm.continuous.continuousAt.eventually_ne hm0).filter_mono nhdsWithin_le_nhds] with z hz
  change -(m z) * ((z-s) * (deriv F z / (m z * Z z))) = (z-s)*(-deriv F z / Z z)
  by_cases h : Z z = 0
  · simp [h]
  · field_simp [h, hz]

/-- In particular the computed residue at every positive-multiplicity zero
in the open arithmetic strip is nonzero. -/
theorem ramifiedMellin_residue_ne_zero {s : ℂ} (hs : s.re < 1) {k : ℕ} (hk : k ≠ 0) :
    -((2 : ℂ)^(1-s)-1) * (k : ℂ) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (ramifiedMellin_multiplier_ne_zero hs)) (Nat.cast_ne_zero.mpr hk)

/-- Every zero of the actual Riemann zeta function supplies a finite positive
Gaussian multiplicity, a simple pole of the once-inverted checkerboard,
and its exact nonzero residue. No location or order is an input. -/
theorem riemannZeta_zero_ramified_inverse_residue {s : ℂ} (hz : riemannZeta s = 0) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let Z := fun w ↦ riemannZeta w * DirichletCharacter.LFunction χ w
    let H := fun z ↦ -deriv (fun w ↦ ((2 : ℂ)^(1-w)-1)*Z w) z / Z z
    ∃ k : ℕ, 0 < k ∧ analyticOrderAt Z s = k ∧
      meromorphicOrderAt H s = -1 ∧
      Tendsto (fun z ↦ (z-s)*H z) (𝓝[≠] s) (𝓝 (-((2 : ℂ)^(1-s)-1) * k)) ∧
      -((2 : ℂ)^(1-s)-1) * (k : ℂ) ≠ 0 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let Z := fun w ↦ riemannZeta w * DirichletCharacter.LFunction χ w
  have hs : s.re < 1 := lt_of_not_ge (fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz)
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hZ : AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro w hw
    exact ((differentiableAt_riemannZeta hw).mul (χ.differentiableAt_LFunction w (.inl hw))).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have h2re : 1 < (2 : ℂ).re := by norm_num
  have h2Z : Z 2 ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h2re)
    (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) h2re.le)
  have ho2 := (hZ 2 h2).analyticOrderAt_eq_zero.mpr h2Z
  have hfin := hZ.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected h2 hs1
    (ho2 ▸ ENat.coe_ne_top 0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  have hZs : Z s = 0 := by simp [Z, hz]
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hZ s hs1).analyticOrderAt_ne_zero.mpr hZs hk.symm
  obtain ⟨n, rfl⟩ := Nat.exists_add_one_eq.mpr (Nat.pos_of_ne_zero hk0)
  refine ⟨n+1, by omega, hk.symm, ramifiedMellin_inverse_simple_pole hs Z (hZ s hs1) n ?_,
    ramifiedMellin_inverse_residue hs Z (hZ s hs1) (n+1) hk.symm,
    ramifiedMellin_residue_ne_zero hs (Nat.succ_ne_zero n)⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hk.symm


/-- At an actual Riemann zero, a continuous packet multiplier nonzero at
that point preserves the Gaussian pole in the smoothed dyadic prime sum.
The pole coefficient uses the multiplicity of the full Gaussian product. -/
theorem riemannZeta_zero_dyadic_packet_residue {s : ℂ} (hz : riemannZeta s = 0)
    (A : ℂ → ℂ) (hA : ContinuousAt A s) (hA0 : A s ≠ 0) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let Z := fun w ↦ riemannZeta w * χ.LFunction w
    ∃ k : ℕ, 0 < k ∧ analyticOrderAt Z s = k ∧
      Tendsto (fun z ↦ (z-s)*((2-(2:ℂ)^z)*A z*(-deriv Z z / Z z)))
        (𝓝[≠] s) (𝓝 (-(k:ℂ)*(2-(2:ℂ)^s)*A s)) ∧
      -(k:ℂ)*(2-(2:ℂ)^s)*A s ≠ 0 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let Z := fun w ↦ riemannZeta w * χ.LFunction w
  obtain ⟨k,hkpos,hk,_⟩ := riemannZeta_zero_ramified_inverse_residue hz
  have hs : s.re < 1 := lt_of_not_ge (fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz)
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hZ : AnalyticAt ℂ Z s := by
    have ha : AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) := by
      apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
      intro w hw
      exact ((differentiableAt_riemannZeta hw).mul
        (χ.differentiableAt_LFunction w (.inl hw))).differentiableWithinAt
    exact ha s hs1
  have hm0 : 2-(2:ℂ)^s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt : ‖(2:ℂ)^s‖ < 2 := by
      rw [show ‖(2:ℂ)^s‖ = (2:ℝ)^s.re by exact Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) s]
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
    rw [← heq] at hlt
    norm_num at hlt
  have hmult : ContinuousAt (fun z : ℂ ↦ (2-(2:ℂ)^z)*A z) s := by
    apply ContinuousAt.mul _ hA
    fun_prop (disch := norm_num)
  have hres := (tendsto_logDeriv_of_finite_order hZ k hk).neg.mul
    (hmult.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨k,hkpos,hk,?_,mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hkpos.ne')) hm0) hA0⟩
  rw [mul_assoc]
  apply hres.congr
  intro z
  simp only [logDeriv_apply, neg_div]
  ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.ramifiedMellin_multiplier_ne_zero
#print axioms CompactDualSpectrum.ramifiedMellin_preserves_order

#print axioms CompactDualSpectrum.ramifiedMellin_inverse_simple_pole

#print axioms CompactDualSpectrum.tendsto_logDeriv_of_finite_order
#print axioms CompactDualSpectrum.ramifiedMellin_inverse_residue

#print axioms CompactDualSpectrum.ramifiedMellin_residue_ne_zero

#print axioms CompactDualSpectrum.riemannZeta_zero_ramified_inverse_residue

#print axioms CompactDualSpectrum.riemannZeta_zero_dyadic_packet_residue
