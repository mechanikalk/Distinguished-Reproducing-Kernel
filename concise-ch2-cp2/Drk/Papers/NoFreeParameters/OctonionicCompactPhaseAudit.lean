import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding

/-!
An explicit quarter phase and inverter among genuine product automorphisms of
the existing real Fano octonion algebra. No multiplication of unit octonions
is treated as an associative group action. Both automorphisms fix the real
unit and preserve the real metric and the vector-valued boundary bracket.

On a specified real four-dimensional complex-coordinate slice, the quarter
is EXACTLY the existing axisEmbedding iCircle. Its inverter acts on that slice
by complex conjugation. Consequently it conjugates, rather than preserves,
the literal compact complex scalar kernel. Interior probes detect the defect.

These statements identify an explicit reference slice and its actual quarter
action; they do not identify a hypothetical full DRK presentation family or
make the inverter complex-linear on the full compact section carrier. No
universal octonionic exclusion is asserted.
-/

noncomputable section
namespace Drk.FPL.OctonionicCompactPhaseAudit

open OctonionicBoundaryObstruction KernelJetCarrier ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

/-- Quarter rotation of two Fano planes, fixing the other three axes. -/
-- Review role: SUPPORT | OctonionicCompactPhaseAudit.quarterVertical
def quarterVertical : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![v 0, -v 3, v 2, v 1, v 5, -v 4, v 6]
  invFun v := ![v 0, v 3, v 2, -v 1, -v 5, v 4, v 6]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- A Fano-compatible involution reversing that quarter rotation. -/
-- Review role: SUPPORT | OctonionicCompactPhaseAudit.inverterVertical
def inverterVertical : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![-v 0, v 1, v 2, -v 3, v 4, -v 5, -v 6]
  invFun v := ![-v 0, v 1, v 2, -v 3, v 4, -v 5, -v 6]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- The quarter automorphism on the real octonion carrier. -/
-- Review role: SUPPORT | OctonionicCompactPhaseAudit.quarter
def quarter : Horizontal ≃ₗ[ℝ] Horizontal :=
  (LinearEquiv.refl ℝ ℝ).prodCongr quarterVertical

/-- Its inverter, on the same real carrier. -/
-- Review role: SUPPORT | OctonionicCompactPhaseAudit.inverter
def inverter : Horizontal ≃ₗ[ℝ] Horizontal :=
  (LinearEquiv.refl ℝ ℝ).prodCongr inverterVertical

/-- Both preserve the real imaginary-coordinate metric. Together with their
fixed real coordinate this also preserves the full octonion Euclidean metric. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.vertical_gram
theorem vertical_gram (u v : Vertical) :
    gram (quarterVertical u) (quarterVertical v) = gram u v ∧
      gram (inverterVertical u) (inverterVertical v) = gram u v := by
  constructor
  · simp [gram, quarterVertical, Fin.sum_univ_succ]
    ring
  · simp [gram, inverterVertical, Fin.sum_univ_succ]

/-- Fano multiplication's imaginary cross product is preserved, not merely
its norm or a chosen scalar component. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.vertical_cross
theorem vertical_cross (u v : Vertical) :
    cross (quarterVertical u) (quarterVertical v) = quarterVertical (cross u v) ∧
      cross (inverterVertical u) (inverterVertical v) = inverterVertical (cross u v) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [cross, quarterVertical, inverterVertical] <;> ring

private theorem product_of_vertical (V : Vertical ≃ₗ[ℝ] Vertical)
    (hg : ∀ u v, gram (V u) (V v) = gram u v)
    (hc : ∀ u v, cross (V u) (V v) = V (cross u v)) (x y : Horizontal) :
    octMul ((LinearEquiv.refl ℝ ℝ).prodCongr V x)
      ((LinearEquiv.refl ℝ ℝ).prodCongr V y) =
      (LinearEquiv.refl ℝ ℝ).prodCongr V (octMul x y) := by
  apply Prod.ext
  · exact congrArg (fun t => x.1 * y.1 - t) (hg x.2 y.2)
  · change x.1 • V y.2 + y.1 • V x.2 + cross (V x.2) (V y.2) =
      V (x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)
    rw [hc, map_add, map_add, map_smul, map_smul]

/-- Genuine real octonion algebra automorphisms, with all products retained. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.product_automorphisms
theorem product_automorphisms (x y : Horizontal) :
    octMul (quarter x) (quarter y) = quarter (octMul x y) ∧
      octMul (inverter x) (inverter y) = inverter (octMul x y) := by
  exact ⟨product_of_vertical quarterVertical (fun u v => (vertical_gram u v).1)
      (fun u v => (vertical_cross u v).1) x y,
    product_of_vertical inverterVertical (fun u v => (vertical_gram u v).2)
      (fun u v => (vertical_cross u v).2) x y⟩

/-- Their action respects the full ordered octonionic boundary bracket. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.bracket_covariance
theorem bracket_covariance (x y : Horizontal) :
    beta (quarter x) (quarter y) = quarterVertical (beta x y) ∧
      beta (inverter x) (inverter y) = inverterVertical (beta x y) := by
  have hq (x : Horizontal) : octConj (quarter x) = quarter (octConj x) := by
    apply Prod.ext
    · rfl
    · exact (map_neg quarterVertical x.2).symm
  have hb (x : Horizontal) : octConj (inverter x) = inverter (octConj x) := by
    apply Prod.ext
    · rfl
    · exact (map_neg inverterVertical x.2).symm
  constructor
  · rw [beta, hq, (product_automorphisms (octConj x) y).1]
    rfl
  · rw [beta, hb, (product_automorphisms (octConj x) y).2]
    rfl

/-- Both fix the real horizontal axis pointwise. -/
-- Review role: BRIDGE | OctonionicCompactPhaseAudit.fixed_real_axis
theorem fixed_real_axis (r : ℝ) :
    quarter (r, 0) = (r, 0) ∧ inverter (r, 0) = (r, 0) := by
  simp [quarter, inverter]

/-- Four applications of the same quarter automorphism give the identity. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.quarter_fourth
theorem quarter_fourth (x : Horizontal) : quarter (quarter (quarter (quarter x))) = x := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [quarter, quarterVertical]

/-- The inverter is an involution. No quaternionic square is attributed to it. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.inverter_square
theorem inverter_square (x : Horizontal) : inverter (inverter x) = x := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [inverter, inverterVertical]

/-- The inversion relation is calculated on the full octonion carrier. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.inverts_quarter
theorem inverts_quarter (x : Horizontal) :
    inverter (quarter (inverter x)) = quarter.symm x := by
  apply quarter.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [quarter, inverter, quarterVertical, inverterVertical]

/-- The real four-plane with complex coordinates (z0,z1), embedded as
Re(z0)+Im(z0)e0+Re(z1)e1+Im(z1)e3 in the stated Fano convention. -/
-- Review role: SUPPORT | OctonionicCompactPhaseAudit.slice
def slice : (Fin 2 → ℂ) →ₗ[ℝ] Horizontal where
  toFun z := ((z 0).re, ![(z 0).im, (z 1).re, 0, (z 1).im, 0, 0, 0])
  map_add' z w := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;> simp
  map_smul' a z := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;> simp

/-- The slice loses no source coordinate; no surjectivity onto octonions is asserted. -/
-- Review role: BRIDGE | OctonionicCompactPhaseAudit.slice_injective
theorem slice_injective : Function.Injective slice := by
  intro z w h
  have hr := congrArg Prod.fst h
  have h0 := congrArg (fun x : Horizontal => x.2 0) h
  have h1 := congrArg (fun x : Horizontal => x.2 1) h
  have h3 := congrArg (fun x : Horizontal => x.2 3) h
  funext i
  fin_cases i
  · apply Complex.ext
    · exact hr
    · exact h0
  · apply Complex.ext
    · exact h1
    · exact h3

/-- The reference octonionic automorphism RESTRICTS to the literal actual
quarter input, rather than a balanced or arbitrarily chosen phase action. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.quarter_slice
theorem quarter_slice (z : Fin 2 → ℂ) :
    quarter (slice z) =
      slice ((axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  apply Prod.ext
  · simp [quarter, slice, axisEmbedding, QuaternionicPhaseEmbedding.iCircle,
      dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;>
      simp [quarter, quarterVertical, slice, axisEmbedding,
        QuaternionicPhaseEmbedding.iCircle, dotProduct, Fin.sum_univ_two]

/-- The inverter preserves this slice as a REAL space and conjugates its
complex coordinates. It is not thereby a complex-linear section transport. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.inverter_slice
theorem inverter_slice (z : Fin 2 → ℂ) :
    inverter (slice z) = slice (fun i => star (z i)) := by
  apply Prod.ext
  · simp [inverter, slice]
  · funext i
    fin_cases i <;> simp [inverter, inverterVertical, slice]

/-- The scalar compact kernel under the induced inverter action is complex
conjugated. Its real metric alone does not make this literal kernel fixed. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.compact_kernel_conjugated
theorem compact_kernel_conjugated (z w : Fin 2 → ℂ) :
    kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
      star (kernel true 3 z w) := by
  simp [kernel, overlap]

/-- Exact nonzero scalar-kernel defect on two half-radius interior probes. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.compact_kernel_defect
theorem compact_kernel_defect :
    kernel true 3 (![Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0] -
      kernel true 3 (![-Complex.I / 2, 0] : Fin 2 → ℂ) ![1 / 2, 0] =
        (47 / 32 : ℂ) * Complex.I := by
  apply Complex.ext <;>
    norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, pow_succ]

/-- The induced inverter cannot be declared an exact symmetry of the SAME
complex scalar compact kernel. This is a local reference-slice obstruction. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.not_bare_compact_symmetry
theorem not_bare_compact_symmetry :
    ¬ ∀ z w : Fin 2 → ℂ,
      kernel true 3 (fun i => star (z i)) (fun i => star (w i)) = kernel true 3 z w := by
  intro h
  have he := h ![Complex.I / 2, 0] ![1 / 2, 0]
  have hd := compact_kernel_defect
  have hz : (fun i : Fin 2 => star ((![Complex.I / 2, 0] : Fin 2 → ℂ) i)) =
      ![-Complex.I / 2, 0] := by ext i; fin_cases i <;> simp
  have hw : (fun i : Fin 2 => star ((![1 / 2, 0] : Fin 2 → ℂ) i)) =
      ![1 / 2, 0] := by ext i; fin_cases i <;> simp
  rw [hz, hw] at he
  rw [he, sub_self] at hd
  have hi := congrArg Complex.im hd
  norm_num at hi

/-- No complex scalar kernel on the full octonion carrier can restrict to
this literal compact kernel and be exactly invariant under the calculated
inverter. No surjectivity of the slice or complex linearity of the inverter
is assumed. Requiring this same compact restriction is explicit. -/
-- Review role: MAIN | OctonionicCompactPhaseAudit.no_invariant_compact_extension
theorem no_invariant_compact_extension (K : Horizontal → Horizontal → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice z) (slice w) = kernel true 3 z w)
    (hinv : ∀ x y : Horizontal, K (inverter x) (inverter y) = K x y) : False := by
  apply not_bare_compact_symmetry
  intro z w
  calc
    kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
        K (slice (fun i => star (z i))) (slice (fun i => star (w i))) :=
      (hrestrict _ _).symm
    _ = K (inverter (slice z)) (inverter (slice w)) := by rw [inverter_slice, inverter_slice]
    _ = K (slice z) (slice w) := hinv _ _
    _ = kernel true 3 z w := hrestrict _ _

end Drk.FPL.OctonionicCompactPhaseAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
