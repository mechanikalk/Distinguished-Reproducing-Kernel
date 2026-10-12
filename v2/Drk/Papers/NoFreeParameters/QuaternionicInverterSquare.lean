import Drk.Papers.NoFreeParameters.OctonionicInverterSquare
import Drk.Papers.NoFreeParameters.QuaternionicGeneratorContraction

/-!
A square-root obstruction for a single complex scalar kernel on a quaternionic
horizontal carrier. Conjugation by `(1+j)/sqrt(2)` has signed-permutation
coordinates `(r,i,j,k) ↦ (r,k,j,-i)`; its square is conjugation by `j`.

The compact chart uses all four real coordinates of ONE quaternion. Thus the
argument applies to every `Fin m → ℍ` with a specified coordinate `a : Fin m`,
including `m = 1`, without requiring a two-quaternion embedding. The square
acts on this real chart as conjugation of both complex coordinates.

Squaring either a uniformly linear or uniformly conjugating weighted law on
the SAME complex scalar fiber gives a linear weighted law. Normalization of
the literal compact cubic restriction then contradicts this conjugation.
The shared scalar-kernel restriction and its transport law remain explicit
hypotheses; no assertion here supplies them for all possible DRK candidates.
-/

noncomputable section
namespace Drk.FPL.QuaternionicInverterSquare

open Quaternion QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open KernelJetCarrier CompactKernelTransportNormalization
open scoped BigOperators

local notation "ℍ" => Quaternion ℝ

private theorem j_norm : normSq jUnit = 1 := by
  norm_num [jUnit, normSq_def']

/-- The root is a genuine quaternionic inner automorphism on every coordinate. -/
-- Review role: SUPPORT | QuaternionicInverterSquare.inverterRoot
def inverterRoot (m : ℕ) : Horizontal m ≃ₗ[ℝ] Horizontal m :=
  horizontalConjugation m unitJ unitJ_normSq

/-- Its square is the genuine conjugation by `j`. -/
-- Review role: SUPPORT | QuaternionicInverterSquare.inverter
def inverter (m : ℕ) : Horizontal m ≃ₗ[ℝ] Horizontal m :=
  horizontalConjugation m jUnit j_norm

/-- The exact signed permutation realized by the unit-quaternion root. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_coordinates
theorem root_coordinates (q : ℍ) :
    conjugation unitJ q = ⟨q.re, q.imK, q.imJ, -q.imI⟩ := by
  apply Quaternion.ext <;>
    simp [conjugation, unitJ] <;>
    ring_nf <;> norm_num [halfSqrtTwo_sq] <;> ring

/-- The same scalar root preserves the full quaternion multiplication. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_product
theorem root_product (x y : ℍ) :
    conjugation unitJ (x * y) = conjugation unitJ x * conjugation unitJ y :=
  conjugation_mul unitJ unitJ_normSq x y

/-- The complete real horizontal metric is preserved in arbitrary dimension. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_gram
theorem root_gram {m : ℕ} (x y : Horizontal m) :
    horizontalGram (inverterRoot m x) (inverterRoot m y) = horizontalGram x y :=
  horizontalConjugation_preserves_gram unitJ unitJ_normSq x y

/-- The complete vector-valued quaternionic bracket transports through the root. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_bracket
theorem root_bracket {m : ℕ} (x y : Horizontal m) :
    bracket (inverterRoot m x) (inverterRoot m y) =
      verticalAction unitJ unitJ_normSq (bracket x y) :=
  horizontalConjugation_bracket unitJ unitJ_normSq x y

/-- In particular the root fixes every real-coordinate horizontal label. -/
-- Review role: BRIDGE | QuaternionicInverterSquare.root_fixes_real
theorem root_fixes_real {m : ℕ} (x : Fin m → ℝ) :
    inverterRoot m (fun i => (x i : ℍ)) = fun i => (x i : ℍ) :=
  horizontalConjugation_fixes_real unitJ unitJ_normSq x

/-- Two applications give `j` conjugation on the whole carrier. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_square
theorem root_square {m : ℕ} (x : Horizontal m) :
    inverterRoot m (inverterRoot m x) = inverter m x := by
  funext i
  change conjugation unitJ (conjugation unitJ (x i)) = conjugation jUnit (x i)
  rw [root_coordinates, root_coordinates]
  apply Quaternion.ext <;> simp [conjugation, jUnit]

/-- Four applications restore the whole horizontal carrier. -/
-- Review role: MAIN | QuaternionicInverterSquare.root_fourth
theorem root_fourth {m : ℕ} (x : Horizontal m) :
    inverterRoot m (inverterRoot m (inverterRoot m (inverterRoot m x))) = x := by
  rw [root_square, root_square]
  funext i
  apply Quaternion.ext <;> simp [inverter, horizontalConjugation, conjugation, jUnit]

/-- A real-linear identification of the complex two-chart with one quaternion. -/
-- Review role: SUPPORT | QuaternionicInverterSquare.scalarSlice
def scalarSlice : (Fin 2 → ℂ) →ₗ[ℝ] ℍ where
  toFun z := ⟨(z 0).re, (z 0).im, (z 1).re, (z 1).im⟩
  map_add' z w := by apply Quaternion.ext <;> simp
  map_smul' c z := by apply Quaternion.ext <;> simp

/-- Embed that chart into a specified quaternionic coordinate. A coordinate
exists even for `m = 1`; no two-quaternion hypothesis is present. -/
-- Review role: SUPPORT | QuaternionicInverterSquare.slice
def slice {m : ℕ} (a : Fin m) : (Fin 2 → ℂ) →ₗ[ℝ] Horizontal m where
  toFun z := Pi.single a (scalarSlice z)
  map_add' z w := by simp [map_add, Pi.single_add]
  map_smul' c z := by
    classical
    funext i
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]

/-- The real chart retains both complex coordinates faithfully. -/
-- Review role: MAIN | QuaternionicInverterSquare.slice_injective
theorem slice_injective {m : ℕ} (a : Fin m) : Function.Injective (slice a) := by
  intro z w h
  have hs : scalarSlice z = scalarSlice w := by
    simpa [slice] using congrFun h a
  funext i
  fin_cases i
  · apply Complex.ext
    · exact congrArg (fun q : ℍ => q.re) hs
    · exact congrArg (fun q : ℍ => q.imI) hs
  · apply Complex.ext
    · exact congrArg (fun q : ℍ => q.imJ) hs
    · exact congrArg (fun q : ℍ => q.imK) hs

/-- The quaternionic real metric restricts to the standard real metric of C². -/
-- Review role: MAIN | QuaternionicInverterSquare.slice_gram
theorem slice_gram {m : ℕ} (a : Fin m) (z w : Fin 2 → ℂ) :
    horizontalGram (slice a z) (slice a w) =
      (star (z 0) * w 0 + star (z 1) * w 1).re := by
  classical
  unfold horizontalGram
  rw [Finset.sum_eq_single a]
  · simp [slice, scalarSlice, Complex.mul_re]
    ring
  · intro b _ hb
    simp [slice, hb]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- The root's square conjugates both complex coordinates of the SAME slice. -/
-- Review role: MAIN | QuaternionicInverterSquare.inverter_slice
theorem inverter_slice {m : ℕ} (a : Fin m) (z : Fin 2 → ℂ) :
    inverter m (slice a z) = slice a (fun i => star (z i)) := by
  classical
  funext i
  by_cases hi : i = a
  · subst i
    apply Quaternion.ext <;>
      simp [inverter, horizontalConjugation, conjugation, jUnit, slice, scalarSlice]
  · simp [inverter, horizontalConjugation, conjugation, slice, hi]

/-- Arbitrary scalar weights cannot make this inverter linear on a kernel
with the stated literal compact restriction. -/
-- Review role: MAIN | QuaternionicInverterSquare.no_weighted_inverter_extension
theorem no_weighted_inverter_extension {m : ℕ} (a : Fin m)
    (K : Horizontal m → Horizontal m → ℂ) (weight : Horizontal m → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice a z) (slice a w) = kernel true 3 z w)
    (htransport : ∀ x y,
      K (inverter m x) (inverter m y) = weight x * star (weight y) * K x y) : False := by
  apply no_weighted_compact_conjugation (fun z => weight (slice a z))
  intro z w
  have h := htransport (slice a z) (slice a w)
  rw [inverter_slice, inverter_slice, hrestrict, hrestrict] at h
  exact h

/-- Both uniform scalar categories fail for the genuine root symmetry.
The square's scalar parity is calculated, not imposed independently. -/
-- Review role: MAIN | QuaternionicInverterSquare.no_semilinear_compact_extension
theorem no_semilinear_compact_extension {m : ℕ} (a : Fin m)
    (K : Horizontal m → Horizontal m → ℂ) (weight : Horizontal m → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice a z) (slice a w) = kernel true 3 z w)
    (htransport :
      (∀ x y, K (inverterRoot m x) (inverterRoot m y) =
        weight x * star (weight y) * K x y) ∨
      (∀ x y, K (inverterRoot m x) (inverterRoot m y) =
        weight x * star (weight y) * star (K x y))) : False := by
  rcases htransport with h | h
  · apply no_weighted_inverter_extension a K
      (fun x => weight (inverterRoot m x) * weight x) hrestrict
    intro x y
    simpa only [root_square] using
      OctonionicInverterSquare.linear_transport_square K weight (inverterRoot m) h x y
  · apply no_weighted_inverter_extension a K
      (fun x => weight (inverterRoot m x) * star (weight x)) hrestrict
    intro x y
    simpa only [root_square] using
      OctonionicInverterSquare.conjugating_transport_square K weight (inverterRoot m) h x y

end Drk.FPL.QuaternionicInverterSquare
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
