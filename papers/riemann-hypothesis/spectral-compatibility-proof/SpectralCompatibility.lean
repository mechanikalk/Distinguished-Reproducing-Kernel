import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed Casimir criterion and generated-root covariance. The covariance
route derives spectral compatibility from the common-action identities.
`radialAxis` is a set, not an operator construction. -/

namespace CompactDualSpectrum

noncomputable def casimir (s : ℂ) : ℂ := 4 * s * (s - 1)

def radialAxis : Set ℂ := {z | z.im = 0 ∧ z.re ≤ -1}

theorem casimir_im (s : ℂ) :
    (casimir s).im = 8 * (s.re - 1 / 2) * s.im := by
  simp [casimir, Complex.mul_re, Complex.mul_im]
  ring

theorem casimir_re (s : ℂ) :
    (casimir s).re = -1 + 4 * (s.re - 1 / 2) ^ 2 - 4 * s.im ^ 2 := by
  simp [casimir, Complex.mul_re, Complex.mul_im]
  ring

/-- The pointwise lower bound in the radial Friedrichs form calculation. -/
theorem radial_potential_ge_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    1 ≤ 1 + ((1 - t ^ 2) * (3 + t ^ 2)) / (16 * t ^ 2) := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hq : 0 ≤ ((1 - t ^ 2) * (3 + t ^ 2)) / (16 * t ^ 2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht2) (by positivity)) (by positivity)
  linarith

/-- Exact confinement, including real parameters; no nonreal-root premise. -/
theorem casimir_mem_radialAxis_iff (s : ℂ) :
    casimir s ∈ radialAxis ↔ s.re = 1 / 2 := by
  change ((casimir s).im = 0 ∧ (casimir s).re ≤ -1) ↔ _
  rw [casimir_im, casimir_re]
  constructor
  · rintro ⟨hi, hr⟩
    rcases mul_eq_zero.mp hi with hb | him
    · linarith
    · rw [him] at hr
      nlinarith [sq_nonneg (s.re - 1 / 2)]
  · intro hline
    constructor
    · rw [hline]
      ring
    · rw [hline]
      nlinarith [sq_nonneg s.im]

/-- The explicit geometric spectral axis is exactly the real-parameter range. -/
theorem mem_radialAxis_iff (z : ℂ) :
    z ∈ radialAxis ↔ ∃ t : ℝ, z = ((-1 - t ^ 2 : ℝ) : ℂ) := by
  constructor
  · rintro ⟨hi, hr⟩
    refine ⟨Real.sqrt (-1 - z.re), ?_⟩
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      rw [Real.sq_sqrt (by linarith)]
      ring
    · exact hi
  · rintro ⟨t, rfl⟩
    change (0 = 0 ∧ -1 - t ^ 2 ≤ -1)
    exact ⟨rfl, by nlinarith [sq_nonneg t]⟩

/-- Nonvanishing on the resolvent set and zero-set inclusion are contrapositives. -/
theorem compatibility_iff_resolvent_nonvanishing (X : ℂ → ℂ) (D : Set ℂ) :
    (∀ s ∈ D, X s = 0 → casimir s ∈ radialAxis) ↔
      (∀ s ∈ D, casimir s ∉ radialAxis → X s ≠ 0) := by
  constructor
  · intro h s hs hnot hz
    exact hnot (h s hs hz)
  · intro h s hs hz
    by_contra hnot
    exact h s hs hnot hz

/-- `hcoverage` includes strip location; `hcompat` is the native spectral target.
Neither hypothesis is proved by defining the scalar arithmetic function. -/
theorem riemannHypothesis_of_spectral_compatibility (X : ℂ → ℂ) (D : Set ℂ)
    (hcoverage : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s ∈ D ∧ X s = 0)
    (hcompat : ∀ s ∈ D, X s = 0 → casimir s ∈ radialAxis) :
    RiemannHypothesis := by
  intro s hz hnontrivial hone
  obtain ⟨hs, hX⟩ := hcoverage s hz hnontrivial hone
  exact (casimir_mem_radialAxis_iff s).mp (hcompat s hs hX)

theorem riemannHypothesis_of_resolvent_nonvanishing (X : ℂ → ℂ) (D : Set ℂ)
    (hcoverage : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s ∈ D ∧ X s = 0)
    (hresolvent : ∀ s ∈ D, casimir s ∉ radialAxis → X s ≠ 0) :
    RiemannHypothesis :=
  riemannHypothesis_of_spectral_compatibility X D hcoverage
    ((compatibility_iff_resolvent_nonvanishing X D).mpr hresolvent)

section Covariance

variable {E G H : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup G] [Module ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Project the common graph action to the compact readout, R = P.comp J. -/
theorem kernel_core_covariance
    (J : E →ₗ[ℂ] G) (P : G →ₗ[ℂ] H)
    (V : E →ₗ[ℂ] E) (W : G →ₗ[ℂ] G) (U : H →ₗᵢ[ℂ] H)
    (hgraph : W.comp J = J.comp V)
    (hcompact : P.comp W = U.toLinearMap.comp P) :
    (P.comp J).comp V = U.toLinearMap.comp (P.comp J) := by
  calc
    (P.comp J).comp V = P.comp (J.comp V) := rfl
    _ = P.comp (W.comp J) := by rw [hgraph]
    _ = (P.comp W).comp J := rfl
    _ = U.toLinearMap.comp (P.comp J) := by rw [hcompact]; rfl

/-- At one nonzero logarithmic scale, covariance and a nonzero readout force the line. -/
theorem covariance_forces_line
    (R : E →ₗ[ℂ] H) (V : E →ₗ[ℂ] E) (U : H →ₗᵢ[ℂ] H)
    {s : ℂ} {t : ℝ} {u : E} (ht : t ≠ 0) (hu : R u ≠ 0)
    (hcharacter : V u = Complex.exp ((s - 1 / 2) * (t : ℂ)) • u)
    (hcovariance : R.comp V = U.toLinearMap.comp R) :
    s.re = 1 / 2 := by
  have heigen : Complex.exp ((s - 1 / 2) * (t : ℂ)) • R u = U (R u) := by
    have h := LinearMap.congr_fun hcovariance u
    simpa only [LinearMap.comp_apply, hcharacter, map_smul,
      LinearIsometry.coe_toLinearMap] using h
  have hnorm := congrArg norm heigen
  rw [norm_smul, U.norm_map] at hnorm
  have hunit : ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hu)
    simpa only [one_mul] using hnorm
  rw [Complex.norm_exp] at hunit
  have hzero : ((s - 1 / 2) * (t : ℂ)).re = 0 := by simpa using hunit
  have hprod : (s.re - 1 / 2) * t = 0 := by
    simpa [Complex.mul_re] using hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ht)

/-- One common action and the retained root readouts supply spectral compatibility. -/
theorem spectral_compatibility_of_kernel_covariance
    (X : ℂ → ℂ) (D : Set ℂ)
    (J : E →ₗ[ℂ] G) (P : G →ₗ[ℂ] H)
    (V : E →ₗ[ℂ] E) (W : G →ₗ[ℂ] G) (U : H →ₗᵢ[ℂ] H)
    {t : ℝ} (ht : t ≠ 0)
    (hgraph : W.comp J = J.comp V)
    (hcompact : P.comp W = U.toLinearMap.comp P)
    (hroots : ∀ s ∈ D, X s = 0 → ∃ u : E,
      P (J u) ≠ 0 ∧ V u = Complex.exp ((s - 1 / 2) * (t : ℂ)) • u) :
    ∀ s ∈ D, X s = 0 → casimir s ∈ radialAxis := by
  intro s hs hz
  obtain ⟨u, hu, hcharacter⟩ := hroots s hs hz
  exact (casimir_mem_radialAxis_iff s).mpr
    (covariance_forces_line (P.comp J) V U ht hu hcharacter
      (kernel_core_covariance J P V W U hgraph hcompact))

/-- The covariance route consumes the existing action identities, not an hcompat axiom. -/
theorem riemannHypothesis_of_kernel_covariance
    (X : ℂ → ℂ) (D : Set ℂ)
    (hcoverage : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s ∈ D ∧ X s = 0)
    (J : E →ₗ[ℂ] G) (P : G →ₗ[ℂ] H)
    (V : E →ₗ[ℂ] E) (W : G →ₗ[ℂ] G) (U : H →ₗᵢ[ℂ] H)
    {t : ℝ} (ht : t ≠ 0)
    (hgraph : W.comp J = J.comp V)
    (hcompact : P.comp W = U.toLinearMap.comp P)
    (hroots : ∀ s ∈ D, X s = 0 → ∃ u : E,
      P (J u) ≠ 0 ∧ V u = Complex.exp ((s - 1 / 2) * (t : ℂ)) • u) :
    RiemannHypothesis :=
  riemannHypothesis_of_spectral_compatibility X D hcoverage
    (spectral_compatibility_of_kernel_covariance X D J P V W U ht hgraph hcompact hroots)

end Covariance

/-! The earlier arithmetic factor and diagonal root core are concrete here.
The product formula is used only in the open strip, not at its removable poles. -/

def criticalStrip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}

noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

noncomputable def gaussianZeta (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction chi4 s

noncomputable def arithmeticXi (s : ℂ) : ℂ :=
  s * (s - 1) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * gaussianZeta s

/-- Strip location is proved from zeta's functional equation and nonvanishing. -/
theorem nontrivial_zero_mem_strip {s : ℂ} (hz : riemannZeta s = 0)
    (hnontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : s ∈ criticalStrip := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hgamma : Complex.Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n => exact hnontrivial ⟨n, by simpa [Nat.cast_add, Nat.cast_one] using hn⟩
  have hcompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hgamma
  constructor
  · by_contra hpos
    have hsre : s.re ≤ 0 := le_of_not_gt hpos
    have hs1 : 1 - s ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hz1 : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hs1, completedRiemannZeta_one_sub, hcompleted,
        zero_div]
    exact riemannZeta_ne_zero_of_one_le_re (by
      simp only [Complex.sub_re, Complex.one_re]
      linarith) hz1
  · exact lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)

/-- The completion has precisely the Gaussian factor's zero set inside the strip. -/
theorem arithmeticXi_zero_iff {s : ℂ} (hs : s ∈ criticalStrip) :
    arithmeticXi s = 0 ↔ gaussianZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    simpa [h] using hs.1
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have := hs.2
    simp [heq] at this
  have hpi : (Real.pi : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hg : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs.1
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hpi) hg))

/-- No arithmetic coverage hypothesis remains: these are the actual Mathlib functions. -/
theorem arithmetic_coverage {s : ℂ} (hz : riemannZeta s = 0)
    (hnontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    s ∈ criticalStrip ∧ arithmeticXi s = 0 := by
  have hs := nontrivial_zero_mem_strip hz hnontrivial
  exact ⟨hs, (arithmeticXi_zero_iff hs).mpr (by simp [gaussianZeta, hz])⟩

/-- All distinct strip roots, with no critical-line restriction or finite cutoff.
Multiplicities are unnecessary for confinement; no determinant identity is asserted. -/
def ArithmeticRoot := {s : ℂ // s ∈ criticalStrip ∧ arithmeticXi s = 0}

abbrev ArithmeticCore := ArithmeticRoot →₀ ℂ

noncomputable def rootVector (r : ArithmeticRoot) : ArithmeticCore := Finsupp.single r 1

/-- The finite-support core of the earlier diagonal arithmetic scale representation. -/
noncomputable def rootScale (t : ℝ) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  Finsupp.linearCombination ℂ
    (fun r => Complex.exp ((r.val - 1 / 2) * (t : ℂ)) • rootVector r)

theorem rootVector_ne_zero (r : ArithmeticRoot) : rootVector r ≠ 0 := by
  simp [rootVector]

theorem rootScale_character (t : ℝ) (r : ArithmeticRoot) :
    rootScale t (rootVector r) =
      Complex.exp ((r.val - 1 / 2) * (t : ℂ)) • rootVector r := by
  simp [rootScale, rootVector]

theorem rootScale_zero : rootScale 0 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change rootScale 0 (rootVector r) = rootVector r
  simp [rootScale_character]

theorem rootScale_add (t v : ℝ) :
    rootScale (t + v) = (rootScale t).comp (rootScale v) := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change rootScale (t + v) (rootVector r) = rootScale t (rootScale v (rootVector r))
  simp only [rootScale_character, map_smul, smul_smul, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  rw [mul_comm]

section ArithmeticCovariance

variable {G H : Type*} [AddCommGroup G] [Module ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Arithmetic coverage and root characters are now supplied by constructions above.
Only the common graph identities and nonzero native compact readouts remain inputs. -/
theorem arithmetic_compatibility_of_graph_covariance
    (J : ArithmeticCore →ₗ[ℂ] G) (P : G →ₗ[ℂ] H)
    (W : G →ₗ[ℂ] G) (U : H →ₗᵢ[ℂ] H) {t : ℝ} (ht : t ≠ 0)
    (hgraph : W.comp J = J.comp (rootScale t))
    (hcompact : P.comp W = U.toLinearMap.comp P)
    (hreadout : ∀ r : ArithmeticRoot, P (J (rootVector r)) ≠ 0) :
    ∀ s ∈ criticalStrip, arithmeticXi s = 0 → casimir s ∈ radialAxis := by
  apply spectral_compatibility_of_kernel_covariance arithmeticXi criticalStrip
    J P (rootScale t) W U ht hgraph hcompact
  intro s hs hz
  let r : ArithmeticRoot := ⟨s, hs, hz⟩
  exact ⟨rootVector r, hreadout r, rootScale_character t r⟩

theorem riemannHypothesis_of_arithmetic_graph_covariance
    (J : ArithmeticCore →ₗ[ℂ] G) (P : G →ₗ[ℂ] H)
    (W : G →ₗ[ℂ] G) (U : H →ₗᵢ[ℂ] H) {t : ℝ} (ht : t ≠ 0)
    (hgraph : W.comp J = J.comp (rootScale t))
    (hcompact : P.comp W = U.toLinearMap.comp P)
    (hreadout : ∀ r : ArithmeticRoot, P (J (rootVector r)) ≠ 0) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_spectral_compatibility arithmeticXi criticalStrip
  · intro s hz hnontrivial _
    exact arithmetic_coverage hz hnontrivial
  · exact arithmetic_compatibility_of_graph_covariance J P W U ht hgraph hcompact hreadout

/-- The minimal integrated endpoint: no independent graph or arithmetic inputs.
The compact map must retain every root and intertwine the constructed scale action. -/
theorem riemannHypothesis_of_arithmetic_covariance
    (R : ArithmeticCore →ₗ[ℂ] H) (U : H →ₗᵢ[ℂ] H) {t : ℝ} (ht : t ≠ 0)
    (hcovariance : R.comp (rootScale t) = U.toLinearMap.comp R)
    (hreadout : ∀ r : ArithmeticRoot, R (rootVector r) ≠ 0) :
    RiemannHypothesis :=
  riemannHypothesis_of_arithmetic_graph_covariance LinearMap.id R (rootScale t) U
    ht rfl hcovariance hreadout

end ArithmeticCovariance

/-! Earlier generator-to-Casimir derivation. The source normalization is
C = -I - 4 H^2 = 4 D^2 - I with D = i H. All operations stay on the same core. -/

section GeneratorCasimir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped InnerProductSpace

noncomputable def casimirOfGenerator (D : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (4 : ℂ) • D.comp D - LinearMap.id

theorem casimirOfGenerator_apply (D : E →ₗ[ℂ] E) (v : E) :
    casimirOfGenerator D v = (4 : ℂ) • D (D v) - v := rfl

/-- The Hermitian closure law follows from the skew generator, without an
additional symmetry premise about its Casimir polynomial. -/
theorem casimirOfGenerator_hermitian (D : E →ₗ[ℂ] E)
    (hskew : ∀ x y, ⟪D x, y⟫_ℂ = -⟪x, D y⟫_ℂ) (x y : E) :
    ⟪casimirOfGenerator D x, y⟫_ℂ = ⟪x, casimirOfGenerator D y⟫_ℂ := by
  have hsquare : ⟪D (D x), y⟫_ℂ = ⟪x, D (D y)⟫_ℂ := by
    rw [hskew, hskew, neg_neg]
  have hfour : (starRingEnd ℂ) (4 : ℂ) = 4 := Complex.conj_ofNat 4
  simp [casimirOfGenerator_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hsquare, hfour]

/-- Exact Casimir response from the retained scale character; no imaginary
part of the arithmetic eigenvalue is discarded. -/
theorem casimirOfGenerator_on_root (D : E →ₗ[ℂ] E) {s : ℂ} {v : E}
    (hroot : D v = (s - 1 / 2) • v) : casimirOfGenerator D v = casimir s • v := by
  rw [casimirOfGenerator_apply, hroot, map_smul, hroot, smul_smul, smul_smul]
  calc
    _ = ((4 : ℂ) * ((s - 1 / 2) * (s - 1 / 2)) - 1) • v := by
      rw [sub_smul, one_smul, mul_assoc]
    _ = _ := by congr 1; dsimp [casimir]; ring

/-- The diagonal condition used by RootPacket is a consequence of that exact
response, not a separately supplied scalar identity. -/
theorem casimirOfGenerator_diagonal_compatibility (D : E →ₗ[ℂ] E) {s : ℂ} {v : E}
    (hroot : D v = (s - 1 / 2) • v) :
    ⟪v, casimirOfGenerator D v - casimir s • v⟫_ℂ = 0 := by
  rw [casimirOfGenerator_on_root D hroot, sub_self, inner_zero_right]

variable [NormedSpace ℝ E]

/-- Differentiate the preserved inner product at the identity to obtain the
skew generator on this core. No spectral or arithmetic premise is used. -/
theorem generator_skew_of_isometric_orbit
    (U : ℝ → E →ₗᵢ[ℂ] E) (D : E →ₗ[ℂ] E)
    (hzero : ∀ v, U 0 v = v)
    (hderiv : ∀ v, HasDerivAt (fun t : ℝ => U t v) (D v) 0) (x y : E) :
    ⟪D x, y⟫_ℂ = -⟪x, D y⟫_ℂ := by
  have hd := (hderiv x).inner ℂ (hderiv y)
  have hconstant : (fun t : ℝ => ⟪U t x, U t y⟫_ℂ) =
      (fun _ : ℝ => ⟪x, y⟫_ℂ) := funext (fun t => (U t).inner_map_map x y)
  rw [hconstant, hzero, hzero] at hd
  have hsum := hd.unique (hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℂ)
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hsum)

variable [IsScalarTower ℝ ℂ E]

theorem root_character_derivative (s : ℂ) (v : E) :
    HasDerivAt (fun t : ℝ => Complex.exp ((s - 1 / 2) * (t : ℂ)) • v)
      ((s - 1 / 2) • v) 0 := by
  have hlinear : HasDerivAt (fun t : ℝ => (s - 1 / 2) * (t : ℂ)) (s - 1 / 2) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (s - 1 / 2)
  simpa using hlinear.cexp.smul_const v

/-- Differentiate covariance only along the specified root orbit. This does
not require a bounded readout on an ambient arithmetic space. -/
theorem generator_on_root_of_orbit
    (U : ℝ → E →ₗᵢ[ℂ] E) (D : E →ₗ[ℂ] E) {s : ℂ} {v : E}
    (hderiv : HasDerivAt (fun t : ℝ => U t v) (D v) 0)
    (horbit : ∀ t : ℝ, U t v = Complex.exp ((s - 1 / 2) * (t : ℂ)) • v) :
    D v = (s - 1 / 2) • v := by
  have heq : (fun t : ℝ => U t v) =
      (fun t : ℝ => Complex.exp ((s - 1 / 2) * (t : ℂ)) • v) := funext horbit
  rw [heq] at hderiv
  exact hderiv.unique (root_character_derivative s v)

/-- Apply the derivative argument to the constructed arithmetic root action.
Covariance is required only on this root orbit, not on the entire source space. -/
theorem native_casimir_response_of_scale_covariance
    (R : ArithmeticCore →ₗ[ℂ] E) (U : ℝ → E →ₗᵢ[ℂ] E) (D : E →ₗ[ℂ] E)
    (r : ArithmeticRoot)
    (hderiv : HasDerivAt (fun t : ℝ => U t (R (rootVector r))) (D (R (rootVector r))) 0)
    (hcovariance : ∀ t : ℝ, U t (R (rootVector r)) = R (rootScale t (rootVector r))) :
    casimirOfGenerator D (R (rootVector r)) = casimir r.val • R (rootVector r) := by
  apply casimirOfGenerator_on_root D
  apply generator_on_root_of_orbit U D hderiv
  intro t
  rw [hcovariance, rootScale_character, map_smul]

/-- The two earlier consequences together: Hermitian closure and identified
Casimir response are derived from the same differentiable isometric orbit.
The native realization and the root-orbit identification remain explicit inputs. -/
theorem closure_and_response_of_shared_orbit
    (U : ℝ → E →ₗᵢ[ℂ] E) (D : E →ₗ[ℂ] E)
    (hzero : ∀ v, U 0 v = v)
    (hderiv : ∀ v, HasDerivAt (fun t : ℝ => U t v) (D v) 0)
    {s : ℂ} {v : E}
    (horbit : ∀ t : ℝ, U t v = Complex.exp ((s - 1 / 2) * (t : ℂ)) • v) :
    ⟪casimirOfGenerator D v, v⟫_ℂ = ⟪v, casimirOfGenerator D v⟫_ℂ ∧
      ⟪v, casimirOfGenerator D v - casimir s • v⟫_ℂ = 0 := by
  exact ⟨casimirOfGenerator_hermitian D (generator_skew_of_isometric_orbit U D hzero hderiv) v v,
    casimirOfGenerator_diagonal_compatibility D
      (generator_on_root_of_orbit U D (hderiv v) horbit)⟩

end GeneratorCasimir

/-! Concrete compact stabilizer and reciprocal fiber checks. These use the
affine signed kernel formulas, not a postulated arithmetic compact operator. -/

abbrev CompactChart := ℂ × ℂ

noncomputable def cartanPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

noncomputable def compactCartan (t : ℝ) (z : CompactChart) : CompactChart :=
  (cartanPhase t * z.1, cartanPhase (-t) * z.2)

noncomputable def compactCartanMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![cartanPhase t, cartanPhase (-t), 1]

noncomputable def chartOverlap (z w : CompactChart) : ℂ :=
  z.1 * star w.1 + z.2 * star w.2

noncomputable def compactKernel (z w : CompactChart) : ℂ := (1 + chartOverlap z w) ^ 3

noncomputable def noncompactKernel (z w : CompactChart) : ℂ :=
  ((1 - chartOverlap z w) ^ 3)⁻¹

noncomputable def chartRadius (z : CompactChart) : ℝ :=
  Complex.normSq z.1 + Complex.normSq z.2

theorem cartanPhase_norm (t : ℝ) : ‖cartanPhase t‖ = 1 := by
  simp [cartanPhase, Complex.norm_exp, Complex.mul_re]

theorem cartanPhase_mul_neg (t : ℝ) : cartanPhase t * cartanPhase (-t) = 1 := by
  simp only [cartanPhase, Complex.ofReal_neg, neg_mul, ← Complex.exp_add]
  simp

theorem compactCartan_det_one (t : ℝ) : (compactCartanMatrix t).det = 1 := by
  simpa [compactCartanMatrix, Matrix.det_diagonal, Fin.prod_univ_three] using
    cartanPhase_mul_neg t

theorem cartanPhase_mul_star (t : ℝ) : cartanPhase t * star (cartanPhase t) = 1 := by
  rw [mul_comm]
  change (starRingEnd ℂ) (cartanPhase t) * cartanPhase t = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, cartanPhase_norm]
  norm_num

theorem compactCartan_overlap (t : ℝ) (z w : CompactChart) :
    chartOverlap (compactCartan t z) (compactCartan t w) = chartOverlap z w := by
  simp only [chartOverlap, compactCartan, star_mul]
  calc
    _ = (cartanPhase t * star (cartanPhase t)) * (z.1 * star w.1) +
        (cartanPhase (-t) * star (cartanPhase (-t))) * (z.2 * star w.2) := by ring
    _ = _ := by rw [cartanPhase_mul_star, cartanPhase_mul_star]; simp

theorem compactCartan_preserves_kernels (t : ℝ) (z w : CompactChart) :
    compactKernel (compactCartan t z) (compactCartan t w) = compactKernel z w ∧
    noncompactKernel (compactCartan t z) (compactCartan t w) = noncompactKernel z w := by
  simp only [compactKernel, noncompactKernel, compactCartan_overlap, and_self]

theorem compactCartan_radius (t : ℝ) (z : CompactChart) :
    chartRadius (compactCartan t z) = chartRadius z := by
  simp [chartRadius, compactCartan, Complex.normSq_eq_norm_sq,
    cartanPhase_norm]

/-- Every scalar radial germ is fixed, irrespective of its Casimir parameter. -/
theorem compactCartan_fixes_radial (F : ℝ → ℂ) (t : ℝ) (z : CompactChart) :
    F (chartRadius (compactCartan t z)) = F (chartRadius z) := by
  rw [compactCartan_radius]

noncomputable def compactPullback (t : ℝ) :
    (CompactChart → ℂ) →ₗ[ℂ] (CompactChart → ℂ) where
  toFun f z := f (compactCartan (-t) z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The scalar compact stabilizer fixes the origin, so a normalized germ can
be its eigenfunction only with eigenvalue one. Fiber actions are not covered. -/
theorem compactPullback_eigenvalue {t : ℝ} {f : CompactChart → ℂ} {c : ℂ}
    (hf : f 0 ≠ 0) (heigen : compactPullback t f = c • f) : c = 1 := by
  have h := congrFun heigen 0
  have hc : f 0 = c * f 0 := by simpa [compactPullback, compactCartan] using h
  apply mul_right_cancel₀ hf
  simpa using hc.symm

/-- Literal coefficient-one compact kernel-section readout of the arithmetic basis. -/
noncomputable def kernelSectionReadout (nodes : ArithmeticRoot → CompactChart) :
    ArithmeticCore →ₗ[ℂ] (CompactChart → ℂ) :=
  Finsupp.linearCombination ℂ (fun r z => compactKernel z (nodes r))

theorem kernelSectionReadout_normalized (nodes : ArithmeticRoot → CompactChart)
    (r : ArithmeticRoot) : kernelSectionReadout nodes (rootVector r) 0 = 1 := by
  simp [kernelSectionReadout, rootVector, compactKernel, chartOverlap]

theorem line_character_half_period {gamma : ℝ} (hg : gamma ≠ 0) :
    Complex.exp (((1 / 2 : ℂ) + (gamma : ℂ) * Complex.I - 1 / 2) *
      ((Real.pi / gamma : ℝ) : ℂ)) = -1 := by
  have hgC : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  convert Complex.exp_pi_mul_I using 1
  congr 1
  push_cast
  field_simp
  ring

/-- The literal scalar readout fails even for an on-line nonreal root: at its
half-period the arithmetic character is -1, but evaluation at the fixed origin is 1. -/
theorem kernelSectionReadout_no_half_period_covariance
    (nodes : ArithmeticRoot → CompactChart) (r : ArithmeticRoot)
    {gamma : ℝ} (hg : gamma ≠ 0)
    (hr : r.val = (1 / 2 : ℂ) + (gamma : ℂ) * Complex.I) :
    (kernelSectionReadout nodes).comp (rootScale (Real.pi / gamma)) ≠
      (compactPullback (Real.pi / gamma)).comp (kernelSectionReadout nodes) := by
  intro hcov
  have h := LinearMap.congr_fun hcov (rootVector r)
  have heigen : compactPullback (Real.pi / gamma) (kernelSectionReadout nodes (rootVector r)) =
      (-1 : ℂ) • kernelSectionReadout nodes (rootVector r) := by
    simpa only [LinearMap.comp_apply, rootScale_character, map_smul, hr,
      line_character_half_period hg] using h.symm
  have hbad := compactPullback_eigenvalue
    (by rw [kernelSectionReadout_normalized]; exact one_ne_zero) heigen
  norm_num at hbad

/-- The reciprocal pair embedded in the homogeneous three-dimensional frame. -/
noncomputable def reciprocalFrame (s : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp ((s - 1 / 2) * (t : ℂ)),
    Complex.exp (-((s - 1 / 2) * (t : ℂ))), 1]

/-- Exact determinant one holds for the reciprocal frame at every complex parameter. -/
theorem reciprocalFrame_det_one (s : ℂ) (t : ℝ) : (reciprocalFrame s t).det = 1 := by
  simp [reciprocalFrame, Matrix.det_diagonal, Fin.prod_univ_three, ← Complex.exp_add]

theorem character_unit_norm_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ = 1 ↔ s.re = 1 / 2 := by
  rw [Complex.norm_exp]
  have hre : ((s - 1 / 2) * (t : ℂ)).re = (s.re - 1 / 2) * t := by
    simp [Complex.mul_re]
  rw [hre]
  constructor
  · intro h
    have hz : (s.re - 1 / 2) * t = 0 := by simpa using h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ht)
  · intro h
    simp [h]

/-- Determinant one is not positive-norm preservation, even within the open strip. -/
theorem reciprocalFrame_det_one_without_unit_norm :
    let s : ℂ := 3 / 4 + Complex.I
    s ∈ criticalStrip ∧ (reciprocalFrame s 1).det = 1 ∧
      ‖Complex.exp ((s - 1 / 2) * (1 : ℂ))‖ ≠ 1 := by
  dsimp
  refine ⟨by norm_num [criticalStrip], reciprocalFrame_det_one _ _, ?_⟩
  intro h
  have hline := (character_unit_norm_iff (3 / 4 + Complex.I) (t := 1) one_ne_zero).mp
    (by simpa using h)
  norm_num at hline

private theorem complex_star_mul_self_one_iff (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  change (starRingEnd ℂ) z * z = 1 ↔ _
  rw [← Complex.normSq_eq_conj_mul_self]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
    nlinarith [norm_nonneg z]
  · intro h
    rw [Complex.normSq_eq_norm_sq, h]
    norm_num

/-- The full positive Gram equation for the reciprocal fiber, not merely det = 1. -/
theorem reciprocalFrame_positive_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (reciprocalFrame s t).conjTranspose * reciprocalFrame s t = 1 ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
    have hstar : star (Complex.exp ((s - 1 / 2) * (t : ℂ))) *
        Complex.exp ((s - 1 / 2) * (t : ℂ)) = 1 := by
      simpa [reciprocalFrame, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        using hentry
    exact (character_unit_norm_iff s ht).mp ((complex_star_mul_self_one_iff _).mp hstar)
  · intro hline
    have hpos := (complex_star_mul_self_one_iff _).mpr
      ((character_unit_norm_iff s ht).mpr hline)
    have hneg : star (Complex.exp (-((s - 1 / 2) * (t : ℂ)))) *
        Complex.exp (-((s - 1 / 2) * (t : ℂ))) = 1 := by
      apply (complex_star_mul_self_one_iff _).mpr
      simp [Complex.norm_exp, Complex.mul_re, hline]
    rw [reciprocalFrame, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one]
    funext i
    fin_cases i
    · exact hpos
    · exact hneg
    · simp

noncomputable def reciprocalDefect (s : ℂ) (t : ℝ) : ℝ :=
  ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ ^ 2 +
    ‖Complex.exp (-((s - 1 / 2) * (t : ℂ)))‖ ^ 2 - 2

/-- The determinant-one pair has a nonnegative, explicitly coercive norm defect. -/
theorem reciprocalDefect_eq_square (s : ℂ) (t : ℝ) :
    reciprocalDefect s t =
      (‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ -
        ‖Complex.exp (-((s - 1 / 2) * (t : ℂ)))‖) ^ 2 := by
  have hprod : ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ *
      ‖Complex.exp (-((s - 1 / 2) * (t : ℂ)))‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add]
    simp
  dsimp [reciprocalDefect]
  nlinarith

theorem reciprocalDefect_nonneg (s : ℂ) (t : ℝ) : 0 ≤ reciprocalDefect s t := by
  rw [reciprocalDefect_eq_square]
  exact sq_nonneg _

theorem reciprocalDefect_zero_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    reciprocalDefect s t = 0 ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have heq := reciprocalDefect_eq_square s t
    have hprod : ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ *
        ‖Complex.exp (-((s - 1 / 2) * (t : ℂ)))‖ = 1 := by
      rw [← norm_mul, ← Complex.exp_add]
      simp
    have hab : ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ =
        ‖Complex.exp (-((s - 1 / 2) * (t : ℂ)))‖ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (heq.symm.trans h))
    rw [← hab] at hprod
    apply (character_unit_norm_iff s ht).mp
    nlinarith [norm_nonneg (Complex.exp ((s - 1 / 2) * (t : ℂ)))]
  · intro hline
    norm_num [reciprocalDefect, Complex.norm_exp, Complex.mul_re, hline]

/-- Taking the two requirements together closes the local frame calculation.
Their admission for every arithmetic root is not a consequence of this equivalence. -/
theorem reciprocalFrame_simultaneous_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ((reciprocalFrame s t).det = 1 ∧
      (reciprocalFrame s t).conjTranspose * reciprocalFrame s t = 1) ↔ s.re = 1 / 2 := by
  rw [reciprocalFrame_det_one, reciprocalFrame_positive_iff s ht]
  simp

end CompactDualSpectrum

#print axioms CompactDualSpectrum.radial_potential_ge_one
#print axioms CompactDualSpectrum.casimir_mem_radialAxis_iff
#print axioms CompactDualSpectrum.mem_radialAxis_iff
#print axioms CompactDualSpectrum.riemannHypothesis_of_spectral_compatibility
#print axioms CompactDualSpectrum.riemannHypothesis_of_resolvent_nonvanishing
#print axioms CompactDualSpectrum.kernel_core_covariance
#print axioms CompactDualSpectrum.spectral_compatibility_of_kernel_covariance
#print axioms CompactDualSpectrum.riemannHypothesis_of_kernel_covariance
#print axioms CompactDualSpectrum.nontrivial_zero_mem_strip
#print axioms CompactDualSpectrum.arithmeticXi_zero_iff
#print axioms CompactDualSpectrum.arithmetic_coverage
#print axioms CompactDualSpectrum.rootScale_zero
#print axioms CompactDualSpectrum.rootScale_add
#print axioms CompactDualSpectrum.riemannHypothesis_of_arithmetic_graph_covariance
#print axioms CompactDualSpectrum.riemannHypothesis_of_arithmetic_covariance
#print axioms CompactDualSpectrum.casimirOfGenerator_hermitian
#print axioms CompactDualSpectrum.casimirOfGenerator_on_root
#print axioms CompactDualSpectrum.generator_skew_of_isometric_orbit
#print axioms CompactDualSpectrum.generator_on_root_of_orbit
#print axioms CompactDualSpectrum.native_casimir_response_of_scale_covariance
#print axioms CompactDualSpectrum.closure_and_response_of_shared_orbit
#print axioms CompactDualSpectrum.compactCartan_det_one
#print axioms CompactDualSpectrum.compactCartan_preserves_kernels
#print axioms CompactDualSpectrum.compactCartan_fixes_radial
#print axioms CompactDualSpectrum.kernelSectionReadout_no_half_period_covariance
#print axioms CompactDualSpectrum.reciprocalFrame_det_one_without_unit_norm
#print axioms CompactDualSpectrum.reciprocalFrame_positive_iff
#print axioms CompactDualSpectrum.reciprocalDefect_nonneg
#print axioms CompactDualSpectrum.reciprocalDefect_zero_iff
#print axioms CompactDualSpectrum.reciprocalFrame_simultaneous_iff
