import Drk.Papers.NoFreeParameters.QuaternionicCubicValuePhase
import Drk.Papers.NoFreeParameters.QuaternionicDiscreteSeriesDiagonal

/-!
Origin-action comparison for the ACTUAL four bidegrees of homogeneous cubics
on C² ⊕ C². Three infinitesimal generators of each factor are calculated
from polynomial substitution in the fundamental quaternion matrices. Their
negative squared sum is 15 on pure cubics and 11 on mixed cubics. The degree
one value action of the specified noncompact section family has squared sum3.
Consequently no nonzero REAL-linear origin intertwiner exists between these
computed actions. No scalar-line choice or inverse-kernel formula is used.

The monomial bases below are unnormalized; no standard-coordinate metric or
skew-adjointness is asserted for them. The polynomial action and its Casimir
are unchanged by the invertible multinomial normalization of the existing
compact evaluator. Identifying an arbitrary candidate with this cubic carrier
and the specified noncompact cocycle is NOT proved here.
This is the twenty-complex-dimensional quaternionic compact cubic carrier,
not the ten-complex-dimensional CH² compact section carrier. All generators
use polynomial substitution in the displayed matrices; changing consistently
to inverse pullbacks reverses their signs and leaves the Casimir unchanged.
The radial noncompact theorem identifies degree only: the full origin-action
identification is explicitly retained in the final intertwining premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicOriginCasimir
open Quaternion QuaternionicGeneratorContraction QuaternionicSymmetricCubeDualAudit

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.Spin
abbrev Spin (n : ℕ) := Fin (n + 1) → ℂ

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.polynomial
def polynomial (n : ℕ) (c : Spin n) (z : Fin 2 → ℂ) : ℂ :=
  ∑ k, c k * z 0 ^ (n - k.val) * z 1 ^ k.val

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.action
def action (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (c : Spin n) (z : Fin 2 → ℂ) : ℂ := polynomial n c (A.mulVec z)

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.unit
def unit (a : Fin 3) : ℍ := ![iUnit, jUnit, kUnit] a

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.generatorMatrix
def generatorMatrix (n : ℕ) (a : Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j =>
    if a = 0 then
      if i = j then Complex.I * ((n : ℂ) - 2 * (j.val : ℂ)) else 0
    else
      let up : ℂ := if i.val = j.val + 1 then (n - j.val : ℕ) else 0
      let down : ℂ := if i.val + 1 = j.val then (j.val : ℂ) else 0
      if a = 1 then up - down else Complex.I * (up + down)

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.generator
def generator (n : ℕ) (a : Fin 3) : Spin n →ₗ[ℝ] Spin n :=
  (generatorMatrix n a).mulVecLin.restrictScalars ℝ

private theorem affine_derivative (n : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (c : Spin n) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => action n (1 + (t : ℂ) • B) c z)
      (∑ k, c k * (((n - k.val : ℕ) : ℂ) * z 0 ^ (n - k.val - 1) *
        (B.mulVec z) 0 * z 1 ^ k.val +
        z 0 ^ (n - k.val) * (k.val : ℂ) * z 1 ^ (k.val - 1) * (B.mulVec z) 1)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hx (j : Fin 2) : HasDerivAt
      (fun t : ℝ => z j + (t : ℂ) * (B.mulVec z) j) ((B.mulVec z) j) 0 := by
    simpa using (ht.mul_const ((B.mulVec z) j)).const_add (z j)
  have h := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    (((hx 0).pow (n - k.val)).mul ((hx 1).pow k.val)).const_mul (c k))
  convert h using 1
  · funext t
    simp [action, polynomial, Matrix.add_mulVec, Matrix.smul_mulVec, mul_assoc]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Pi.pow_apply]
    ring

private theorem fundamental_affine (a : Fin 3) (t : ℝ) :
    fundamental (1 + t • unit a) = 1 + (t : ℂ) • fundamental (unit a) := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [unit, fundamental, iUnit, jUnit, kUnit]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The generators are derived from literal quaternionic polynomial
substitution, not introduced through their desired Casimir values. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.generator_derivative
theorem generator_derivative (n : ℕ) (hn : n ≤ 3) (a : Fin 3)
    (c : Spin n) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => action n (fundamental (1 + t • unit a)) c z)
      (polynomial n (generator n a c) z) 0 := by
  have h := affine_derivative n (fundamental (unit a)) c z
  simp_rw [fundamental_affine]
  convert h using 1
  interval_cases n <;> fin_cases a <;> apply Complex.ext <;>
    norm_num [polynomial, generator, generatorMatrix, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ, unit, fundamental,
      iUnit, jUnit, kUnit, pow_succ] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The finite matrix calculation retains the actual three unit generators. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.spin_casimir
theorem spin_casimir (n : ℕ) (hn : n ≤ 3) (c : Spin n) :
    -(∑ a, generator n a (generator n a c)) =
      ((n * (n + 2) : ℕ) : ℝ) • c := by
  funext i
  interval_cases n <;> fin_cases i <;> apply Complex.ext <;>
    norm_num [generator, generatorMatrix, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, Fin.succ, Finset.sum_apply, Matrix.mul_apply] <;>
    ring_nf

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.Cubic
abbrev Cubic := (d : Fin 4) → Fin (d.val + 1) → Spin (3 - d.val)

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.cubicPolynomial
def cubicPolynomial (c : Cubic) (z w : Fin 2 → ℂ) : ℂ :=
  ∑ d, ∑ j, polynomial d.val (fun i => c d i j) z *
    w 0 ^ (3 - d.val - j.val) * w 1 ^ j.val

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.cubicGenerator
def cubicGenerator (factor : Fin 2) (a : Fin 3) : Cubic →ₗ[ℝ] Cubic where
  toFun c d i j := if factor = 0 then
    generator d.val a (fun k => c d k j) i else
    generator (3 - d.val) a (c d i) j
  map_add' c e := by
    funext d i j
    by_cases h : factor = 0
    · simp only [h, reduceIte]
      exact congrFun ((generator d.val a).map_add (fun k => c d k j) (fun k => e d k j)) i
    · simp [h, map_add]
  map_smul' r c := by
    funext d i j
    by_cases h : factor = 0
    · simp only [h, reduceIte]
      exact congrFun ((generator d.val a).map_smul r (fun k => c d k j)) i
    · simp [h, map_smul]

private theorem cubicPolynomial_flip (c : Cubic) (z w : Fin 2 → ℂ) :
    cubicPolynomial c z w =
      ∑ d, ∑ i, z 0 ^ (d.val - i.val) * z 1 ^ i.val *
        polynomial (3 - d.val) (c d i) w := by
  unfold cubicPolynomial polynomial
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The full direct sum action is obtained by the literal substitution in
the two coordinate blocks of a homogeneous cubic in four variables. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.cubic_generator_derivative
theorem cubic_generator_derivative (factor : Fin 2) (a : Fin 3)
    (c : Cubic) (z w : Fin 2 → ℂ) :
    HasDerivAt (fun t : ℝ => if factor = 0 then
      cubicPolynomial c ((fundamental (1 + t • unit a)).mulVec z) w else
      cubicPolynomial c z ((fundamental (1 + t • unit a)).mulVec w))
      (cubicPolynomial (cubicGenerator factor a c) z w) 0 := by
  fin_cases factor
  · have h := HasDerivAt.sum (u := Finset.univ) (fun d _ =>
      HasDerivAt.sum (u := Finset.univ) (fun j _ =>
        (generator_derivative d.val (by omega) a (fun i => c d i j) z).mul_const
          (w 0 ^ (3 - d.val - j.val) * w 1 ^ j.val)))
    simpa [cubicPolynomial, cubicGenerator, action, mul_assoc] using h
  · have h := HasDerivAt.sum (u := Finset.univ) (fun d _ =>
      HasDerivAt.sum (u := Finset.univ) (fun i _ =>
        (generator_derivative (3 - d.val) (by omega) a (c d i) w).const_mul
          (z 0 ^ (d.val - i.val) * z 1 ^ i.val)))
    simpa [cubicPolynomial_flip, cubicGenerator, action] using h

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.cubicCasimir
def cubicCasimir (c : Cubic) : Cubic :=
  -(∑ f, ∑ a, cubicGenerator f a (cubicGenerator f a c))

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.weight
def weight (d : Fin 4) : ℝ :=
  d.val * (d.val + 2) + (3 - d.val : ℕ) * ((3 - d.val : ℕ) + 2)

/-- Both origin factors are retained. The pure weights are15 and the mixed
weights11; none equals the degree-one target weight3. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.cubic_casimir
theorem cubic_casimir (c : Cubic) (d : Fin 4) :
    cubicCasimir c d = weight d • c d := by
  funext i j
  have hleft := congrFun (spin_casimir d.val (by omega) (fun k => c d k j)) i
  have hright := congrFun (spin_casimir (3 - d.val) (by omega) (c d i)) j
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply] at hleft hright
  change -(∑ f, ∑ a, cubicGenerator f a (cubicGenerator f a c) d i j) = _
  simp only [Fin.sum_univ_two, cubicGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    reduceIte, Fin.isValue, one_ne_zero]
  rw [neg_add, hleft, hright, ← add_smul]
  simp [weight, Nat.cast_mul, Nat.cast_add]

-- Review role: SUPPORT | QuaternionicCubicOriginCasimir.targetGenerator
def targetGenerator (n : ℕ) (active factor : Fin 2) (a : Fin 3) : Spin n →ₗ[ℝ] Spin n :=
  if factor = active then generator n a else 0

/-- Either choice of the active compact factor has the same l=1 Casimir. -/
-- Review role: BRIDGE | QuaternionicCubicOriginCasimir.target_casimir
theorem target_casimir (active : Fin 2) (v : Spin 1) :
    -(∑ f, ∑ a, targetGenerator 1 active f a (targetGenerator 1 active f a v)) =
      (3 : ℝ) • v := by
  have h := spin_casimir 1 (by omega) v
  fin_cases active <;> simpa [targetGenerator, Fin.sum_univ_two] using h

private theorem weight_ne_three (d : Fin 4) : weight d - 3 ≠ 0 := by
  fin_cases d <;> norm_num [weight]

private theorem casimir_single (d : Fin 4) (v : Fin (d.val + 1) → Spin (3 - d.val)) :
    cubicCasimir (Pi.single d v) = weight d • (Pi.single d v : Cubic) := by
  funext e
  rw [cubic_casimir]
  by_cases h : e = d
  · subst e
    simp
  · simp [Pi.single_eq_of_ne h]

/-- This excludes even an arbitrary real-linear readout which intertwines
all six calculated origin generators; no injectivity or complex linearity
of the readout is assumed. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.intertwiner_eq_zero
theorem intertwiner_eq_zero (active : Fin 2) (T : Cubic →ₗ[ℝ] Spin 1)
    (hT : ∀ f a c, T (cubicGenerator f a c) = targetGenerator 1 active f a (T c)) :
    T = 0 := by
  have hc (c : Cubic) : T (cubicCasimir c) = (3 : ℝ) • T c := by
    simp only [cubicCasimir, map_neg, map_sum, hT]
    exact target_casimir active (T c)
  have hz (d : Fin 4) (v : Fin (d.val + 1) → Spin (3 - d.val)) :
      T (Pi.single d v) = 0 := by
    have h := hc (Pi.single d v)
    rw [casimir_single, map_smul] at h
    have hh : (weight d - 3) • T (Pi.single d v) = 0 := by
      rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp hh).resolve_left (weight_ne_three d)
  apply LinearMap.ext
  intro c
  have he : c = ∑ d, Pi.single d (c d) := (Finset.univ_sum_single c).symm
  change T c = 0
  rw [he, map_sum]
  simp [hz]

/-- The actual noncompact multiplier selects l=1 at the SAME cubic
diagonal. Combining that calculated selection with full origin covariance
rules out every nonzero evaluation from the entire computed cubic carrier.
The source-family cocycle and this carrier identification remain explicit. -/
-- Review role: MAIN | QuaternionicCubicOriginCasimir.evaluation_eq_zero_of_cubic_diagonal
theorem evaluation_eq_zero_of_cubic_diagonal (l : ℕ) (active : Fin 2)
    (hdiag : QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8)
    (T : Cubic →ₗ[ℝ] Spin l)
    (hT : ∀ f a c, T (cubicGenerator f a c) = targetGenerator l active f a (T c)) :
    T = 0 := by
  have hl := QuaternionicDiscreteSeriesDiagonal.degree_one_of_cubic_diagonal l hdiag
  subst l
  exact intertwiner_eq_zero active T hT

end Drk.FPL.QuaternionicCubicOriginCasimir
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
