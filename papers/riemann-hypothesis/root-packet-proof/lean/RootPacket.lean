import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import AlgebraicClosure
import RealZeroExclusion

/-! Main-manuscript chain: root generation, closure, native diagonal, confinement.
The companion supplies arithmetic coverage, the canonical kernel-response germ,
and its exact Casimir intertwining. Only those identification results are used
below; the existing native-diagonal endpoints and resolvent route are unchanged.
No scalar-return RH endpoint replaces the original route. -/

namespace CompactDualRoot

open scoped InnerProductSpace
open CompactDualSpectrum (ArithmeticRoot ArithmeticCore rootVector)

noncomputable def casimir (rho : ℂ) : ℂ := 4 * rho * (rho - 1)

theorem casimir_im (rho : ℂ) :
    (casimir rho).im = 8 * (rho.re - 1 / 2) * rho.im := by
  simp [casimir, Complex.mul_im, Complex.mul_re]
  ring

theorem diagonal_im (rho : ℂ) (g : ℝ) :
    (casimir rho * (g : ℂ)).im = 8 * (rho.re - 1 / 2) * rho.im * g := by
  simp [Complex.mul_im, casimir_im]

theorem real_diagonal_forces_line {rho : ℂ} {g : ℝ}
    (hnonreal : rho.im ≠ 0) (hg : 0 < g)
    (hreal : (casimir rho * (g : ℂ)).im = 0) :
    rho.re = 1 / 2 := by
  rw [diagonal_im] at hreal
  have hfirst : 8 * (rho.re - 1 / 2) * rho.im = 0 :=
    (mul_eq_zero.mp hreal).resolve_right (ne_of_gt hg)
  have hsecond : 8 * (rho.re - 1 / 2) = 0 :=
    (mul_eq_zero.mp hfirst).resolve_right hnonreal
  linarith

/-- The arithmetic Casimir on the all-root finite-support core. There is no
critical-line restriction, width cutoff, or compact-admission claim here. -/
noncomputable def arithmeticCasimir : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  Finsupp.linearCombination ℂ (fun r => casimir r.val • rootVector r)

theorem arithmeticCasimir_root (r : ArithmeticRoot) :
    arithmeticCasimir (rootVector r) = casimir r.val • rootVector r := by
  simp [arithmeticCasimir, CompactDualSpectrum.rootVector]

/-- The root index, nonzero vector, and arithmetic Casimir action are constructed,
not inputs. This includes every nontrivial zero of Mathlib's zeta function. -/
theorem zeta_zero_has_arithmetic_response {rho : ℂ} (hz : riemannZeta rho = 0)
    (hnontrivial : ¬ ∃ n : ℕ, rho = -2 * (n + 1)) :
    ∃ r : ArithmeticRoot, r.val = rho ∧ rootVector r ≠ 0 ∧
      arithmeticCasimir (rootVector r) = casimir rho • rootVector r := by
  let r : ArithmeticRoot := ⟨rho, CompactDualSpectrum.arithmetic_coverage hz hnontrivial⟩
  exact ⟨r, rfl, CompactDualSpectrum.rootVector_ne_zero r, arithmeticCasimir_root r⟩

/-- Reuse the companion's exact differential intertwining for this file's
arithmetic action. The two arithmetic definitions are definitionally equal. -/
theorem kernel_readout_intertwines :
    CompactDualSpectrum.kernelResponseCasimir.comp CompactDualSpectrum.arithmeticKernelReadout =
      CompactDualSpectrum.arithmeticKernelReadout.comp arithmeticCasimir :=
  CompactDualSpectrum.arithmeticKernelReadout_intertwines

/-- Every nontrivial zeta zero has the already constructed, normalized,
nonzero kernel germ with its actual differential response. No freely chosen
readout, root-admission premise, or critical-line assumption is introduced.
The codomain is formal power series, not an asserted Hilbert closure domain. -/
theorem zeta_zero_has_kernel_response {rho : ℂ} (hz : riemannZeta rho = 0)
    (hnontrivial : ¬ ∃ n : ℕ, rho = -2 * (n + 1)) :
    ∃ r : ArithmeticRoot, r.val = rho ∧
      CompactDualSpectrum.arithmeticKernelReadout (rootVector r) ≠ 0 ∧
      PowerSeries.coeff 0 (CompactDualSpectrum.arithmeticKernelReadout (rootVector r)) = 1 ∧
      CompactDualSpectrum.kernelResponseCasimir
        (CompactDualSpectrum.arithmeticKernelReadout (rootVector r)) =
          casimir rho • CompactDualSpectrum.arithmeticKernelReadout (rootVector r) := by
  obtain ⟨r, hr, _, ha⟩ := zeta_zero_has_arithmetic_response hz hnontrivial
  refine ⟨r, hr, CompactDualSpectrum.arithmeticKernelReadout_ne_zero r,
    CompactDualSpectrum.arithmeticKernelReadout_normalized r, ?_⟩
  have h := LinearMap.congr_fun kernel_readout_intertwines (rootVector r)
  simpa only [LinearMap.comp_apply, ha, map_smul] using h

/-- The remaining analytic premise follows from strip location and the proved
theta-integral exclusion of real zeros. -/
theorem nontrivial_zeta_zero_nonreal {rho : ℂ} (hz : riemannZeta rho = 0)
    (hnontrivial : ¬ ∃ n : ℕ, rho = -2 * (n + 1)) : rho.im ≠ 0 := by
  intro hi
  obtain ⟨hs0, hs1⟩ := CompactDualSpectrum.nontrivial_zero_mem_strip hz hnontrivial
  have hr : rho = (rho.re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  rw [hr] at hz
  exact zeta_real_strip_ne_zero hs0 hs1 hz

/-- With real zeros excluded, the exact remaining scalar condition is equivalent
to RH. This is a reduction, not a proof of its scalar condition. -/
theorem riemannHypothesis_iff_real_casimir_at_zeros :
    RiemannHypothesis ↔ ∀ rho : ℂ, riemannZeta rho = 0 →
      (¬ ∃ n : ℕ, rho = -2 * (n + 1)) → (casimir rho).im = 0 := by
  constructor
  · intro h rho hz hn
    have hone : rho ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
    rw [casimir_im, h rho hz hn hone]
    simp
  · intro h rho hz hn _
    apply real_diagonal_forces_line (g := 1) (nontrivial_zeta_zero_nonreal hz hn) zero_lt_one
    simpa only [Complex.ofReal_one, mul_one] using h rho hz hn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact diagonal decomposition for the same vector and response. The last
term is calculated, not assumed to vanish or replaced by a real part. -/
theorem response_diagonal_split (C : E → E) (rho : ℂ) (v : E) :
    ⟪v, C v⟫_ℂ = casimir rho * ((‖v‖ ^ 2 : ℝ) : ℂ) +
      ⟪v, C v - casimir rho • v⟫_ℂ := by
  have hself : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [inner_sub_right, inner_smul_right, hself]
  ring

/-- The exact rootwise balance. No global transport, Gram identity, domain
identification, or response symmetry is a hypothesis of this calculation. -/
theorem response_imaginary_balance (C : E → E) (rho : ℂ) (v : E) :
    (⟪v, C v⟫_ℂ).im =
      8 * (rho.re - 1 / 2) * rho.im * ‖v‖ ^ 2 +
        (⟪v, C v - casimir rho • v⟫_ℂ).im := by
  have h := congrArg Complex.im (response_diagonal_split C rho v)
  simpa only [Complex.add_im, diagonal_im] using h

/-- Only the skew part of the response discrepancy enters confinement.
The real part of the discrepancy can be nonzero. These two rootwise
conditions are sufficient; this lemma does not derive them from reproduction. -/
theorem root_confinement_of_real_diagonal_discrepancy
    (C : E → E) {rho : ℂ} {v : E} (hnonreal : rho.im ≠ 0) (hv : v ≠ 0)
    (hclosed : (⟪v, C v⟫_ℂ).im = 0)
    (hcompatible : (⟪v, C v - casimir rho • v⟫_ℂ).im = 0) :
    rho.re = 1 / 2 := by
  have h := response_imaginary_balance C rho v
  rw [hclosed, hcompatible, add_zero] at h
  apply real_diagonal_forces_line hnonreal (sq_pos_of_pos (norm_pos_iff.mpr hv))
  rw [diagonal_im]
  exact h.symm

/-- Once the native diagonal is real, the imaginary response discrepancy is
fixed exactly. A Hermitian correction cannot silently retain an incompatible
arithmetic diagonal. This is not a claim that an off-line zeta zero exists. -/
theorem closed_response_discrepancy (C : E → E) (rho : ℂ) (v : E)
    (hclosed : (⟪v, C v⟫_ℂ).im = 0) :
    (⟪v, C v - casimir rho • v⟫_ℂ).im =
      -(8 * (rho.re - 1 / 2) * rho.im * ‖v‖ ^ 2) := by
  have h := response_imaginary_balance C rho v
  rw [hclosed] at h
  linarith

/-- The algebraic graph-lift calculation in the main manuscript, equations
`rootcoremap` and `transportedpencil`. Once an invertible readout is supplied,
root retention and the transported response diagonal are consequences.
This does not identify the conjugated operator with the native compact Casimir. -/
theorem graph_transport_root_response (R : ArithmeticCore ≃ₗ[ℂ] E)
    (r : ArithmeticRoot) :
    R (rootVector r) ≠ 0 ∧
      R.conj arithmeticCasimir (R (rootVector r)) = casimir r.val • R (rootVector r) ∧
      0 < ‖R (rootVector r)‖ ^ 2 ∧
      ⟪R (rootVector r), R.conj arithmeticCasimir (R (rootVector r))⟫_ℂ =
        casimir r.val * ((‖R (rootVector r)‖ ^ 2 : ℝ) : ℂ) := by
  have hv : R (rootVector r) ≠ 0 := by
    intro hz
    apply CompactDualSpectrum.rootVector_ne_zero r
    apply R.injective
    simpa using hz
  have ha : R.conj arithmeticCasimir (R (rootVector r)) =
      casimir r.val • R (rootVector r) := by
    rw [LinearEquiv.conj_apply_apply, R.symm_apply_apply, arithmeticCasimir_root, map_smul]
  refine ⟨hv, ha, sq_pos_of_pos (norm_pos_iff.mpr hv), ?_⟩
  rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp

/-- In the manuscript's conjugated response the arithmetic discrepancy is zero,
but its closure defect is still this explicitly calculated scalar. -/
theorem graph_transport_closure_defect (R : ArithmeticCore ≃ₗ[ℂ] E)
    (r : ArithmeticRoot) :
    (⟪R (rootVector r), R.conj arithmeticCasimir (R (rootVector r))⟫_ℂ).im =
      8 * (r.val.re - 1 / 2) * r.val.im * ‖R (rootVector r)‖ ^ 2 := by
  obtain ⟨_, _, _, hd⟩ := graph_transport_root_response R r
  rw [hd, diagonal_im]

/-- Native values are calculated from the response, not supplied as scalar data.
Only the Casimir action at this vector is used; an orthogonal remainder is allowed. -/
theorem native_response_diagonal (C : E → E) {rho : ℂ} {v : E} (hv : v ≠ 0)
    (hsymm : ⟪C v, v⟫_ℂ = ⟪v, C v⟫_ℂ)
    (hresponse : ⟪v, C v - casimir rho • v⟫_ℂ = 0) :
    0 < ‖v‖ ^ 2 ∧
      ⟪v, C v⟫_ℂ = casimir rho * ((‖v‖ ^ 2 : ℝ) : ℂ) ∧
      (⟪v, C v⟫_ℂ).im = 0 := by
  have hself : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [inner_sub_right, inner_smul_right, hself, sub_eq_zero] at hresponse
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hv), hresponse, ?_⟩
  have h := inner_im_symm (𝕜 := ℂ) v (C v)
  rw [hsymm] at h
  change (⟪v, C v⟫_ℂ).im = -(⟪v, C v⟫_ℂ).im at h
  linarith

/-- Compose the earlier shared-orbit derivation with the native diagonal
calculation. Both response conditions are derived together, not postulated
separately. The native orbit and its arithmetic identification are still inputs. -/
theorem native_diagonal_of_shared_orbit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (U : ℝ → E →ₗᵢ[ℂ] E) (D : E →ₗ[ℂ] E)
    (hzero : ∀ v, U 0 v = v)
    (hderiv : ∀ v, HasDerivAt (fun t : ℝ => U t v) (D v) 0)
    {rho : ℂ} {v : E} (hv : v ≠ 0)
    (horbit : ∀ t : ℝ, U t v = Complex.exp ((rho - 1 / 2) * (t : ℂ)) • v) :
    0 < ‖v‖ ^ 2 ∧
      ⟪v, CompactDualSpectrum.casimirOfGenerator D v⟫_ℂ =
        casimir rho * ((‖v‖ ^ 2 : ℝ) : ℂ) ∧
      (⟪v, CompactDualSpectrum.casimirOfGenerator D v⟫_ℂ).im = 0 := by
  obtain ⟨hc, hr⟩ := CompactDualSpectrum.closure_and_response_of_shared_orbit
    U D hzero hderiv horbit
  exact native_response_diagonal (CompactDualSpectrum.casimirOfGenerator D) hv hc hr

/-- Source-excavation check: for the graph-conjugated arithmetic response,
Hermitian symmetry at a nonreal root is exactly the critical-line condition.
Graph transport proves the response calculation above, not this condition. -/
theorem graph_transport_hermitian_iff (R : ArithmeticCore ≃ₗ[ℂ] E)
    (r : ArithmeticRoot) (hnonreal : r.val.im ≠ 0) :
    (⟪R.conj arithmeticCasimir (R (rootVector r)), R (rootVector r)⟫_ℂ =
      ⟪R (rootVector r), R.conj arithmeticCasimir (R (rootVector r))⟫_ℂ) ↔
      r.val.re = 1 / 2 := by
  obtain ⟨hv, ha, _, hd⟩ := graph_transport_root_response R r
  constructor
  · intro hs
    obtain ⟨hg, hdiag, hi⟩ := native_response_diagonal
      (R.conj arithmeticCasimir) hv hs (by rw [ha, sub_self, inner_zero_right])
    apply real_diagonal_forces_line hnonreal hg
    rw [← hdiag]
    exact hi
  · intro hline
    apply Complex.ext
    · exact inner_re_symm (𝕜 := ℂ) _ _
    · have hi : (⟪R (rootVector r),
          R.conj arithmeticCasimir (R (rootVector r))⟫_ℂ).im = 0 := by
        rw [hd, diagonal_im, hline]
        simp
      have hs := inner_im_symm (𝕜 := ℂ) (R (rootVector r))
        (R.conj arithmeticCasimir (R (rootVector r)))
      change (⟪R (rootVector r), R.conj arithmeticCasimir (R (rootVector r))⟫_ℂ).im =
        -(⟪R.conj arithmeticCasimir (R (rootVector r)), R (rootVector r)⟫_ℂ).im at hs
      linarith

/-- `hclosure` is the native Hermitian consequence of closure, restricted to
closed responses. It is not an assumption about every vector in an ambient space. -/
theorem root_confinement_of_closure (C : E → E) (Closed : E → Prop)
    (hclosure : ∀ v, Closed v → ⟪C v, v⟫_ℂ = ⟪v, C v⟫_ℂ)
    {rho : ℂ} {v : E} (hnonreal : rho.im ≠ 0) (hv : v ≠ 0)
    (hclosed : Closed v) (hresponse : ⟪v, C v - casimir rho • v⟫_ℂ = 0) :
    rho.re = 1 / 2 := by
  obtain ⟨hg, hdiag, hreal⟩ := native_response_diagonal C hv (hclosure v hclosed) hresponse
  apply real_diagonal_forces_line hnonreal hg
  rw [← hdiag]
  exact hreal

/-- Elementary coverage: an additional finite-valued factor cannot cancel a zero. -/
theorem product_covers_zeta_zero (B : ℂ → ℂ) {rho : ℂ}
    (hz : riemannZeta rho = 0) : riemannZeta rho * B rho = 0 := by
  rw [hz, zero_mul]

/-- `hgenerated` records the main manuscript's generated-root/admission result
and identified Casimir response; `hclosure` records its native closure law.
Their proofs are not formalized here. Closure is not defined as diagonal reality. -/
theorem riemannHypothesis_of_manuscript_closure (B : ℂ → ℂ)
    (C : E → E) (Closed : E → Prop)
    (hclosure : ∀ v, Closed v → ⟪C v, v⟫_ℂ = ⟪v, C v⟫_ℂ)
    (hgenerated : ∀ rho : ℂ,
      (¬ ∃ n : ℕ, rho = -2 * (n + 1)) → rho ≠ 1 →
      riemannZeta rho * B rho = 0 →
      ∃ v : E, v ≠ 0 ∧ Closed v ∧ ⟪v, C v - casimir rho • v⟫_ℂ = 0) :
    RiemannHypothesis := by
  intro rho hz hnontrivial hone
  obtain ⟨v, hv, hclosed, hresponse⟩ :=
    hgenerated rho hnontrivial hone (product_covers_zeta_zero B hz)
  exact root_confinement_of_closure C Closed hclosure
    (nontrivial_zeta_zero_nonreal hz hnontrivial) hv hclosed hresponse

/-- Compose the constructed arithmetic response with the native readout.
Only diagonal compatibility is needed, not a full intertwining or Gram identity. -/
theorem native_diagonal_of_arithmetic_response
    (R : ArithmeticCore →ₗ[ℂ] E) (C : E → E) (r : ArithmeticRoot)
    (hv : R (rootVector r) ≠ 0)
    (hsymm : ⟪C (R (rootVector r)), R (rootVector r)⟫_ℂ =
      ⟪R (rootVector r), C (R (rootVector r))⟫_ℂ)
    (hresponse : ⟪R (rootVector r),
      C (R (rootVector r)) - R (arithmeticCasimir (rootVector r))⟫_ℂ = 0) :
    0 < ‖R (rootVector r)‖ ^ 2 ∧
      ⟪R (rootVector r), C (R (rootVector r))⟫_ℂ =
        casimir r.val * ((‖R (rootVector r)‖ ^ 2 : ℝ) : ℂ) ∧
      (⟪R (rootVector r), C (R (rootVector r))⟫_ℂ).im = 0 := by
  rw [arithmeticCasimir_root, map_smul] at hresponse
  exact native_response_diagonal C hv hsymm hresponse

/-- Integrated endpoint using the earlier arithmetic coverage proof, with no
arbitrary arithmetic factor or arithmetic-generation premise. The native
readout, its closure law, and diagonal compatibility still need to be
instantiated; they are not supplied by root enumeration. -/
theorem riemannHypothesis_of_arithmetic_closure
    (R : ArithmeticCore →ₗ[ℂ] E) (C : E → E) (Closed : E → Prop)
    (hclosure : ∀ v, Closed v → ⟪C v, v⟫_ℂ = ⟪v, C v⟫_ℂ)
    (hreadout : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      R (rootVector r) ≠ 0 ∧ Closed (R (rootVector r)))
    (hresponse : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 → ⟪R (rootVector r),
      C (R (rootVector r)) - R (arithmeticCasimir (rootVector r))⟫_ℂ = 0) :
    RiemannHypothesis := by
  intro rho hz hnontrivial _
  obtain ⟨r, hr, _, _⟩ := zeta_zero_has_arithmetic_response hz hnontrivial
  have hzr : riemannZeta r.val = 0 := by rwa [hr]
  obtain ⟨hv, hc⟩ := hreadout r hzr
  obtain ⟨hg, hd, hi⟩ := native_diagonal_of_arithmetic_response R C r hv
    (hclosure _ hc) (hresponse r hzr)
  rw [hr] at hd
  apply real_diagonal_forces_line (nontrivial_zeta_zero_nonreal hz hnontrivial) hg
  rw [← hd]
  exact hi

/-- The existing arithmetic endpoint also works with only imaginary-part
compatibility. Its native closure and compatibility premises remain explicit;
this is a weaker sufficient criterion, not an unconditional RH theorem. -/
theorem riemannHypothesis_of_arithmetic_skew_closure
    (R : ArithmeticCore →ₗ[ℂ] E) (C : E → E)
    (hreadout : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 → R (rootVector r) ≠ 0)
    (hclosed : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      (⟪R (rootVector r), C (R (rootVector r))⟫_ℂ).im = 0)
    (hcompatible : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      (⟪R (rootVector r),
        C (R (rootVector r)) - R (arithmeticCasimir (rootVector r))⟫_ℂ).im = 0) :
    RiemannHypothesis := by
  intro rho hz hnontrivial _
  obtain ⟨r, hr, _, _⟩ := zeta_zero_has_arithmetic_response hz hnontrivial
  have hzr : riemannZeta r.val = 0 := by rwa [hr]
  have hresponse := hcompatible r hzr
  rw [arithmeticCasimir_root, map_smul] at hresponse
  have hn : r.val.im ≠ 0 := by
    rw [hr]
    exact nontrivial_zeta_zero_nonreal hz hnontrivial
  simpa only [hr] using root_confinement_of_real_diagonal_discrepancy C
    hn (hreadout r hzr) (hclosed r hzr) hresponse

/-- A scope check, not a claim that this parameter is a zeta zero. Even unit
normalization and the correct arithmetic Casimir eigenvalue do not supply
Hermitian response. An actual native closure law must do additional work. -/
theorem unit_norm_and_casimir_action_do_not_force_reality :
    let rho : ℂ := 3 / 4 + Complex.I
    let C : ℂ → ℂ := fun z => casimir rho * z
    ‖(1 : ℂ)‖ ^ 2 = 1 ∧ C 1 = casimir rho • (1 : ℂ) ∧
      (⟪(1 : ℂ), C 1⟫_ℂ).im ≠ 0 := by
  dsimp
  refine ⟨by norm_num, by simp, ?_⟩
  simp only [mul_one]
  rw [casimir_im]
  norm_num

end CompactDualRoot

#print axioms CompactDualRoot.zeta_zero_has_arithmetic_response
#print axioms CompactDualRoot.kernel_readout_intertwines
#print axioms CompactDualRoot.zeta_zero_has_kernel_response
#print axioms CompactDualRoot.response_diagonal_split
#print axioms CompactDualRoot.response_imaginary_balance
#print axioms CompactDualRoot.root_confinement_of_real_diagonal_discrepancy
#print axioms CompactDualRoot.closed_response_discrepancy
#print axioms CompactDualRoot.nontrivial_zeta_zero_nonreal
#print axioms CompactDualRoot.graph_transport_root_response
#print axioms CompactDualRoot.graph_transport_closure_defect
#print axioms CompactDualRoot.graph_transport_hermitian_iff
#print axioms CompactDualRoot.native_diagonal_of_shared_orbit
#print axioms CompactDualRoot.riemannHypothesis_iff_real_casimir_at_zeros
#print axioms CompactDualRoot.real_diagonal_forces_line
#print axioms CompactDualRoot.riemannHypothesis_of_manuscript_closure
#print axioms CompactDualRoot.riemannHypothesis_of_arithmetic_closure
#print axioms CompactDualRoot.riemannHypothesis_of_arithmetic_skew_closure
#print axioms CompactDualRoot.unit_norm_and_casimir_action_do_not_force_reality
