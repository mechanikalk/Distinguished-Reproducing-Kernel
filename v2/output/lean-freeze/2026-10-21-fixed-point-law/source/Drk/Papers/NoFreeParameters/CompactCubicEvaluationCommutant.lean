import Drk.Papers.NoFreeParameters.CompactCubicKernelLift

/-!
The common REAL commutant of the full compact cubic evaluation-insertion
family is calculated to be precisely the complex scalar multiplications.
The carrier is the previously derived ten-dimensional span of the literal
kernel sections. Its complex structure is recovered from the entire family,
not required to be preserved by the real-linear map being tested.

The local operator is f ↦ f(w) k_w, the algebraic evaluation-followed-by-kernel-
insertion formula. It is the usual E_w* E_w in the canonical scalar RKHS;
no new Hilbert norm or measure is introduced here. Origin normalization and
one calculated nonreal kernel value fix its commutant. This is not a proof
that an arbitrary candidate transports this same family, nor an H/O exclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicEvaluationCommutant

open CompactCubicSections CompactCubicKernelLift KernelJetCarrier

/-- The actual local evaluation followed by insertion of its kernel section. -/
-- Review role: SUPPORT | CompactCubicEvaluationCommutant.energy
def energy (w : Vec) : sectionSpace →ₗ[ℂ] sectionSpace where
  toFun f := (f : Vec → ℂ) w • kernelVector w
  map_add' f g := by simp [add_smul]
  map_smul' a f := by simp [mul_smul]

-- Review role: BRIDGE | CompactCubicEvaluationCommutant.energy_kernelVector
theorem energy_kernelVector (w z : Vec) :
    energy w (kernelVector z) = kernel true 3 w z • kernelVector w := rfl

private theorem kernelVector_origin (w : Vec) : (kernelVector w : Vec → ℂ) 0 = 1 := by
  simp [kernelVector, kernelSection, kernel, overlap]

private theorem origin_kernelVector (w : Vec) : (kernelVector 0 : Vec → ℂ) w = 1 := by
  simp [kernelVector, kernelSection, kernel, overlap]

-- Review role: BRIDGE | CompactCubicEvaluationCommutant.energy_origin_section
theorem energy_origin_section (w : Vec) (c : ℂ) :
    energy w (c • kernelVector 0) = c • kernelVector w := by
  change (c * (kernelVector 0 : Vec → ℂ) w) • kernelVector w = _
  rw [origin_kernelVector, mul_one]

/-- An interior pair detects the scalar orientation in the SAME cubic kernel. -/
-- Review role: MAIN | CompactCubicEvaluationCommutant.nonreal_kernel_probe
theorem nonreal_kernel_probe :
    kernel true 3 (![Complex.I / 2, 0] : Vec) ![(1 / 2 : ℂ), 0] =
      13 / 16 + (47 / 64 : ℂ) * Complex.I := by
  apply Complex.ext <;>
    norm_num [kernel, overlap, Fin.sum_univ_two, pow_succ, map_ofNat,
      Complex.mul_re, Complex.mul_im]

private def scalarReadout (T : sectionSpace →ₗ[ℝ] sectionSpace) : ℂ →ₗ[ℝ] ℂ where
  toFun c := (T (c • kernelVector 0) : Vec → ℂ) 0
  map_add' c d := by simp [add_smul, map_add]
  map_smul' a c := by
    change (T ((a • c) • kernelVector 0) : Vec → ℂ) 0 =
      a • (T (c • kernelVector 0) : Vec → ℂ) 0
    rw [smul_assoc, map_smul]
    rfl

private theorem real_linear_formula (A : ℂ →ₗ[ℝ] ℂ) (c : ℂ) :
    A c = (c.re : ℂ) * A 1 + (c.im : ℂ) * A Complex.I := by
  have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul]
  simp only [Complex.real_smul]

private theorem scalar_formula_of_probe (A : ℂ →ₗ[ℝ] ℂ)
    (h : A (13 / 16 + (47 / 64 : ℂ) * Complex.I) =
      (13 / 16 + (47 / 64 : ℂ) * Complex.I) * A 1) (c : ℂ) :
    A c = A 1 * c := by
  have hi : A Complex.I = Complex.I * A 1 := by
    rw [real_linear_formula] at h
    norm_num at h
    have hm : (47 / 64 : ℂ) * (A Complex.I - Complex.I * A 1) = 0 := by
      linear_combination h
    have hz : A Complex.I - Complex.I * A 1 = 0 :=
      (mul_eq_zero.mp hm).resolve_left (by norm_num)
    exact sub_eq_zero.mp hz
  rw [real_linear_formula, hi]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- Commutation with the actual full evaluation family forces a single complex
scalar on the entire carrier. T starts only real-linear. No scalar-line
invariance, complex linearity, rank premise, or selected phase weight is assumed. -/
-- Review role: MAIN | CompactCubicEvaluationCommutant.commutant_scalar
theorem commutant_scalar (T : sectionSpace →ₗ[ℝ] sectionSpace)
    (hcomm : ∀ w f, T (energy w f) = energy w (T f)) :
    ∃ a : ℂ, ∀ f, T f = a • f := by
  let A := scalarReadout T
  have hconstant (c : ℂ) : T (c • kernelVector 0) = A c • kernelVector 0 := by
    have h := hcomm 0 (c • kernelVector 0)
    rw [energy_origin_section] at h
    exact h
  have hsection (w : Vec) (c : ℂ) : T (c • kernelVector w) = A c • kernelVector w := by
    rw [← energy_origin_section w c, hcomm, hconstant, energy_origin_section]
  have hoverlap (w z : Vec) : A (kernel true 3 w z) = kernel true 3 w z * A 1 := by
    have ht : T (kernelVector z) = A 1 • kernelVector z := by
      simpa only [one_smul] using hsection z 1
    have h := hcomm w (kernelVector z)
    rw [energy_kernelVector, hsection, ht, map_smul, energy_kernelVector, smul_smul] at h
    have he := congrArg (fun f : sectionSpace => (f : Vec → ℂ) 0) h
    simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      kernelVector_origin, mul_one, mul_comm, one_mul] using he
  have hA (c : ℂ) : A c = A 1 * c := by
    apply scalar_formula_of_probe A _ c
    simpa only [nonreal_kernel_probe] using
      hoverlap (![Complex.I / 2, 0] : Vec) ![(1 / 2 : ℂ), 0]
  refine ⟨A 1, ?_⟩
  intro f
  have hspan : Submodule.span ℂ (Set.range kernelVector) = ⊤ := by
    apply (Submodule.span_range_subtype_eq_top_iff sectionSpace _).mpr
    exact kernel_sections_span_eq
  have hf : f ∈ Submodule.span ℂ (Set.range kernelVector) := hspan ▸ Submodule.mem_top
  have hall : ∀ c : ℂ, T (c • f) = A 1 • (c • f) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨w, rfl⟩ := hf
        intro c
        rw [hsection, hA, mul_smul]
    | zero => intro c; simp
    | add f g _ _ hf hg =>
        intro c
        rw [smul_add, map_add, hf, hg, smul_add]
    | smul d f _ hf =>
        intro c
        simpa only [smul_smul] using hf (c * d)
  simpa only [one_smul] using hall 1

/-- Conversely every complex scalar commutes with the calculated family. -/
-- Review role: BRIDGE | CompactCubicEvaluationCommutant.scalar_commutes_energy
theorem scalar_commutes_energy (a : ℂ) (w : Vec) (f : sectionSpace) :
    a • energy w f = energy w (a • f) := (energy w).map_smul a f |>.symm

end Drk.FPL.CompactCubicEvaluationCommutant
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
