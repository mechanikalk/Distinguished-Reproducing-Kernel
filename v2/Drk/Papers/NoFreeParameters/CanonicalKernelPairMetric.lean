import Drk.Papers.NoFreeParameters.QuaternionicInverterSquare
import Mathlib.Tactic.Positivity

/-!
Two strictly interior canonical chart labels detect a metric defect of the
actual quaternionic/octonionic inverter ROOT, before squaring it. The
invariant here is the normalized squared overlap of two evaluation fibers.
The calculation works on both signed branches and at every positive degree.

The two complex coordinates describe only this local real four-plane. They
are not an ambient dimension assumption. Identification of a candidate's own
kernel readings with these canonical readings is NOT supplied by this file.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CanonicalKernelPairMetric

open KernelJetCarrier
open scoped Quaternion

/-- Normalized squared scalar kernel overlap, with real diagonal entries. -/
-- Review role: SUPPORT | CanonicalKernelPairMetric.kernelAngle
def kernelAngle {X : Type*} (K : X → X → ℂ) (z w : X) : ℝ :=
  Complex.normSq (K z w) / ((K z z).re * (K w w).re)

/-- A half-radius imaginary point on the first coordinate. -/
-- Review role: SUPPORT | CanonicalKernelPairMetric.inputProbe
def inputProbe : Fin 2 → ℂ := ![Complex.I / 2, 0]

/-- A half-radius real point, fixed by each genuine product automorphism. -/
-- Review role: SUPPORT | CanonicalKernelPairMetric.realProbe
def realProbe : Fin 2 → ℂ := ![1 / 2, 0]

/-- The image of `inputProbe` under the actual inverter root. -/
-- Review role: SUPPORT | CanonicalKernelPairMetric.rootProbe
def rootProbe : Fin 2 → ℂ := ![0, -Complex.I / 2]

private theorem probe_overlaps :
    overlap inputProbe realProbe = Complex.I / 4 ∧
    overlap rootProbe realProbe = 0 ∧
    overlap inputProbe inputProbe = 1 / 4 ∧
    overlap rootProbe rootProbe = 1 / 4 ∧
    overlap realProbe realProbe = 1 / 4 := by
  norm_num [overlap, inputProbe, rootProbe, realProbe, Fin.sum_univ_two,
    Complex.star_def, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im]

private theorem angle_pow {X : Type*} (F : X → X → ℂ) (z w : X) (r : ℝ)
    (hz : F z z = (r : ℂ)) (hw : F w w = (r : ℂ)) (p : ℕ) :
    kernelAngle (fun x y => F x y ^ p) z w =
      (Complex.normSq (F z w) / (r * r)) ^ p := by
  simp only [kernelAngle, map_pow, hz, hw, ← Complex.ofReal_pow, Complex.ofReal_re,
    div_pow, mul_pow]

private theorem angle_inv_pow {X : Type*} (F : X → X → ℂ) (z w : X) (r : ℝ)
    (hz : F z z = (r : ℂ)) (hw : F w w = (r : ℂ)) (p : ℕ) :
    kernelAngle (fun x y => (F x y ^ p)⁻¹) z w =
      ((r * r) / Complex.normSq (F z w)) ^ p := by
  simp only [kernelAngle, map_inv₀, map_pow, hz, hw, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [← mul_inv, inv_div_inv, ← mul_pow, ← div_pow]

/-- The compact normalized fiber overlap strictly changes under the root. -/
-- Review role: BRIDGE | CanonicalKernelPairMetric.compact_pair
theorem compact_pair (p : ℕ) :
    kernelAngle (kernel true p) inputProbe realProbe = (17 / 25 : ℝ) ^ p ∧
    kernelAngle (kernel true p) rootProbe realProbe = (16 / 25 : ℝ) ^ p := by
  rcases probe_overlaps with ⟨hzw, hzw', hzz, hzz', hww⟩
  have diag (z : Fin 2 → ℂ) (hz : overlap z z = 1 / 4) :
      1 + overlap z z = ((5 / 4 : ℝ) : ℂ) := by rw [hz]; norm_num
  change kernelAngle (fun z w => (1 + overlap z w) ^ p) inputProbe realProbe = _ ∧
    kernelAngle (fun z w => (1 + overlap z w) ^ p) rootProbe realProbe = _
  rw [angle_pow _ _ _ (5 / 4) (diag _ hzz) (diag _ hww),
    angle_pow _ _ _ (5 / 4) (diag _ hzz') (diag _ hww), hzw, hzw']
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]

/-- The noncompact normalized fiber overlap also changes, in the opposite order. -/
-- Review role: BRIDGE | CanonicalKernelPairMetric.noncompact_pair
theorem noncompact_pair (p : ℕ) :
    kernelAngle (kernel false p) inputProbe realProbe = (9 / 17 : ℝ) ^ p ∧
    kernelAngle (kernel false p) rootProbe realProbe = (9 / 16 : ℝ) ^ p := by
  rcases probe_overlaps with ⟨hzw, hzw', hzz, hzz', hww⟩
  have diag (z : Fin 2 → ℂ) (hz : overlap z z = 1 / 4) :
      1 - overlap z z = ((3 / 4 : ℝ) : ℂ) := by rw [hz]; norm_num
  change kernelAngle (fun z w => ((1 - overlap z w) ^ p)⁻¹) inputProbe realProbe = _ ∧
    kernelAngle (fun z w => ((1 - overlap z w) ^ p)⁻¹) rootProbe realProbe = _
  rw [angle_inv_pow _ _ _ (3 / 4) (diag _ hzz) (diag _ hww),
    angle_inv_pow _ _ _ (3 / 4) (diag _ hzz') (diag _ hww), hzw, hzw']
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]

/-- Every positive degree detects the defect; the degree-zero kernel does not. -/
-- Review role: MAIN | CanonicalKernelPairMetric.pair_ne
theorem pair_ne (compact : Bool) (p : ℕ) (hp : p ≠ 0) :
    kernelAngle (kernel compact p) inputProbe realProbe ≠
      kernelAngle (kernel compact p) rootProbe realProbe := by
  cases compact
  · rw [(noncompact_pair p).1, (noncompact_pair p).2]
    exact ne_of_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) hp)
  · rw [(compact_pair p).1, (compact_pair p).2]
    exact ne_of_gt (pow_lt_pow_left₀ (by norm_num) (by norm_num) hp)

/-- The quaternionic root sends the first actual probe to the second and fixes
its partner. This holds even in a SINGLE quaternionic coordinate. -/
-- Review role: BRIDGE | CanonicalKernelPairMetric.quaternionic_probe_transport
theorem quaternionic_probe_transport {m : ℕ} (a : Fin m) :
    QuaternionicInverterSquare.inverterRoot m
        (QuaternionicInverterSquare.slice a inputProbe) =
      QuaternionicInverterSquare.slice a rootProbe ∧
    QuaternionicInverterSquare.inverterRoot m
        (QuaternionicInverterSquare.slice a realProbe) =
      QuaternionicInverterSquare.slice a realProbe := by
  constructor <;> funext b
  all_goals
    change QuaternionicBoundaryObstruction.conjugation QuaternionicBoundaryObstruction.unitJ
      (QuaternionicInverterSquare.slice a _ b) = _
    rw [QuaternionicInverterSquare.root_coordinates]
    by_cases h : b = a
    · subst b
      apply Quaternion.ext <;>
        norm_num [QuaternionicInverterSquare.slice, QuaternionicInverterSquare.scalarSlice,
          inputProbe, rootProbe, realProbe, Complex.div_re, Complex.div_im]
    · apply Quaternion.ext <;>
        simp [QuaternionicInverterSquare.slice, h]

/-- The same two-probe action holds for the genuine Fano product automorphism. -/
-- Review role: BRIDGE | CanonicalKernelPairMetric.octonionic_probe_transport
theorem octonionic_probe_transport :
    OctonionicInverterSquare.inverterRoot (OctonionicCompactPhaseAudit.slice inputProbe) =
      OctonionicCompactPhaseAudit.slice rootProbe ∧
    OctonionicInverterSquare.inverterRoot (OctonionicCompactPhaseAudit.slice realProbe) =
      OctonionicCompactPhaseAudit.slice realProbe := by
  constructor <;> apply Prod.ext
  · norm_num [OctonionicInverterSquare.inverterRoot,
        OctonionicCompactPhaseAudit.slice, inputProbe, rootProbe, realProbe,
        Complex.div_re, Complex.div_im]
  · funext i
    fin_cases i <;>
        norm_num [OctonionicInverterSquare.inverterRoot, OctonionicInverterSquare.rootVertical,
          OctonionicCompactPhaseAudit.slice, inputProbe, rootProbe, realProbe,
          Complex.div_re, Complex.div_im]
    all_goals rfl
  · norm_num [OctonionicInverterSquare.inverterRoot,
        OctonionicCompactPhaseAudit.slice, inputProbe, rootProbe, realProbe,
        Complex.div_re, Complex.div_im]
  · funext i
    fin_cases i <;>
        norm_num [OctonionicInverterSquare.inverterRoot, OctonionicInverterSquare.rootVertical,
          OctonionicCompactPhaseAudit.slice, inputProbe, rootProbe, realProbe,
          Complex.div_re, Complex.div_im]
    all_goals rfl

end Drk.FPL.CanonicalKernelPairMetric
