import Concise.HermitianCycles
import Mathlib.LinearAlgebra.CrossProduct

/-!
Signed cross-poles with the corrected Hermitian orientation.

This is a source correction, never a proof of the original false orientation.

The manuscript `algebraic/compact-dual-invariants/tex/main.tex:4501` places the
variable in the conjugate-linear slot while equating the result to a complex
linear volume form.  This module proves the corrected orientation and disproves
the printed orientation on the first two standard basis vectors, for both signs.

The witness agrees, in the compact case, with the historical starred cross
product in `Stage3InvolutivePhaseQuotient.lean:5342`.  No source or axiom is
imported from that historical file.
-/

noncomputable section

namespace Concise.CrossPole

open Matrix
open Concise.HermitianCycles

/-- Coordinate alternating product, with its precise relation to mathlib below. -/
def alternatingProduct (a b : Homogeneous) : Homogeneous :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Standard-volume signed pole: conjugate the alternating product and apply Jε. -/
def crossPole (compact : Bool) (a b : Homogeneous) : Homogeneous :=
  let c := alternatingProduct a b
  let s : ℂ := if compact then 1 else -1
  ![star (c 0), s * star (c 1), s * star (c 2)]

/-- Correct Riesz orientation: the freely varying argument is in the linear slot. -/
theorem corrected_riesz (compact : Bool) (a b x : Homogeneous) :
    signedHermitian compact x (crossPole compact a b) = Matrix.det ![a, b, x] := by
  cases compact <;>
    simp [crossPole, alternatingProduct, signedHermitian, Matrix.det_fin_three] <;> ring

/-- Nondegeneracy is proved explicitly by testing all three coordinate vectors. -/
theorem right_nondegenerate (compact : Bool) {p q : Homogeneous}
    (h : ∀ x, signedHermitian compact x p = signedHermitian compact x q) : p = q := by
  have h0 := h ![1, 0, 0]
  have h1 := h ![0, 1, 0]
  have h2 := h ![0, 0, 1]
  cases compact <;>
    simp [signedHermitian] at h0 h1 h2 <;>
    ext i <;> fin_cases i
  all_goals first | exact star_injective h0 | exact star_injective h1 | exact star_injective h2

/-- Corrected existence and uniqueness require no independent/non-null input. -/
theorem corrected_riesz_exists_unique (compact : Bool) (a b : Homogeneous) :
    ∃! p : Homogeneous, ∀ x : Homogeneous,
      signedHermitian compact x p = Matrix.det ![a, b, x] := by
  refine ⟨crossPole compact a b, corrected_riesz compact a b, ?_⟩
  intro p hp
  exact right_nondegenerate compact fun x => (hp x).trans (corrected_riesz compact a b x).symm

/-- Equivalent corrected equation with the pole in the first slot. -/
theorem corrected_riesz_conjugate (compact : Bool) (a b x : Homogeneous) :
    signedHermitian compact (crossPole compact a b) x = star (Matrix.det ![a, b, x]) := by
  rw [signedHermitian_swap, corrected_riesz]

/-- This local coordinate expression is the standard alternating product. -/
theorem alternatingProduct_eq_crossProduct (a b : Homogeneous) :
    alternatingProduct a b = crossProduct a b := rfl

/-- The signed pole vanishes precisely when its alternating product vanishes. -/
theorem crossPole_eq_zero_iff (compact : Bool) (a b : Homogeneous) :
    crossPole compact a b = 0 ↔ alternatingProduct a b = 0 := by
  unfold crossPole
  generalize alternatingProduct a b = c
  cases compact <;> simp [funext_iff, Fin.forall_fin_succ]

/-- Nonvanishing requires exactly independence, not a separate nonnull assumption. -/
theorem crossPole_ne_zero_iff (compact : Bool) (a b : Homogeneous) :
    crossPole compact a b ≠ 0 ↔ LinearIndependent ℂ ![a, b] := by
  rw [ne_eq, crossPole_eq_zero_iff, alternatingProduct_eq_crossProduct,
    ← crossProduct_ne_zero_iff_linearIndependent]

/-- The corrected pole is Hermitian-orthogonal to its first input. -/
theorem incident_left (compact : Bool) (a b : Homogeneous) :
    signedHermitian compact a (crossPole compact a b) = 0 := by
  rw [corrected_riesz]
  simp [Matrix.det_fin_three]
  ring

/-- The corrected pole is Hermitian-orthogonal to its second input. -/
theorem incident_right (compact : Bool) (a b : Homogeneous) :
    signedHermitian compact b (crossPole compact a b) = 0 := by
  rw [corrected_riesz]
  simp [Matrix.det_fin_three]
  ring

theorem crossPole_add_left (compact : Bool) (a b c : Homogeneous) :
    crossPole compact (a + b) c = crossPole compact a c + crossPole compact b c := by
  cases compact <;> ext i <;> fin_cases i <;>
    simp [crossPole, alternatingProduct, star_add, star_sub, StarMul.star_mul] <;> ring

theorem crossPole_add_right (compact : Bool) (a b c : Homogeneous) :
    crossPole compact a (b + c) = crossPole compact a b + crossPole compact a c := by
  cases compact <;> ext i <;> fin_cases i <;>
    simp [crossPole, alternatingProduct, star_add, star_sub, StarMul.star_mul] <;> ring

/-- Both input scalars are conjugated; this is the corrected antilinearity law. -/
theorem crossPole_smul (compact : Bool) (r s : ℂ) (a b : Homogeneous) :
    crossPole compact (r • a) (s • b) = star (r * s) • crossPole compact a b := by
  cases compact <;> ext i <;> fin_cases i <;>
    simp [crossPole, alternatingProduct, Pi.smul_apply, smul_eq_mul,
      star_sub, StarMul.star_mul] <;> ring

/-- Corrected mixed Lagrange identity: the exterior pairing is conjugated. -/
theorem mixed_lagrange (compact : Bool) (a b c d : Homogeneous) :
    signedHermitian compact (crossPole compact a b) (crossPole compact c d) =
      star (signedHermitian compact a c * signedHermitian compact b d -
        signedHermitian compact a d * signedHermitian compact b c) := by
  cases compact <;>
    simp [crossPole, alternatingProduct, signedHermitian, star_add, star_sub, StarMul.star_mul] <;>
    ring

/-- The self-Gram formula survives the orientation correction unchanged. -/
theorem self_lagrange (compact : Bool) (a b : Homogeneous) :
    signedHermitian compact (crossPole compact a b) (crossPole compact a b) =
      signedHermitian compact a a * signedHermitian compact b b -
        signedHermitian compact a b * signedHermitian compact b a := by
  rw [mixed_lagrange]
  simp only [star_sub, StarMul.star_mul, ← signedHermitian_swap]
  ring

/-- Conjugation leaves the mixed modulus unchanged, as needed for polar spread. -/
theorem normSq_mixed_lagrange (compact : Bool) (a b c d : Homogeneous) :
    Complex.normSq (signedHermitian compact (crossPole compact a b) (crossPole compact c d)) =
      Complex.normSq (signedHermitian compact a c * signedHermitian compact b d -
        signedHermitian compact a d * signedHermitian compact b c) := by
  rw [mixed_lagrange]
  exact Complex.normSq_conj _

/-- For the column-pair convention (a',b')=(a,b)M the multiplier is conjugate det M.
This polynomial identity holds even for singular M; invertibility is needed only
when descending to a change of projective representatives. -/
theorem input_covariance (compact : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Homogeneous) :
    crossPole compact (M 0 0 • a + M 1 0 • b) (M 0 1 • a + M 1 1 • b) =
      star M.det • crossPole compact a b := by
  cases compact <;> ext i <;> fin_cases i <;>
    simp [crossPole, alternatingProduct, Matrix.det_fin_two, Pi.smul_apply,
      smul_eq_mul, star_add, star_sub, StarMul.star_mul] <;> ring

/-- Determinant transport for the row-volume convention used in the Riesz equation. -/
theorem volume_mulVec (g : Matrix (Fin 3) (Fin 3) ℂ) (a b x : Homogeneous) :
    Matrix.det ![g.mulVec a, g.mulVec b, g.mulVec x] = g.det * Matrix.det ![a, b, x] := by
  have hm : Matrix.of ![g.mulVec a, g.mulVec b, g.mulVec x] =
      Matrix.of ![a, b, x] * g.transpose := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  calc
    Matrix.det ![g.mulVec a, g.mulVec b, g.mulVec x] =
        Matrix.det (Matrix.of ![g.mulVec a, g.mulVec b, g.mulVec x]) := rfl
    _ = Matrix.det (Matrix.of ![a, b, x] * g.transpose) := congrArg Matrix.det hm
    _ = g.det * Matrix.det (Matrix.of ![a, b, x]) := by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm]
    _ = g.det * Matrix.det ![a, b, x] := rfl

/-- Signed unitary covariance has conjugate determinant character. Surjectivity
is derived from preservation of the nondegenerate form, not added as a premise. -/
theorem unitary_covariance (compact : Bool) (g : Matrix (Fin 3) (Fin 3) ℂ)
    (hg : ∀ x y : Homogeneous,
      signedHermitian compact (g.mulVec x) (g.mulVec y) = signedHermitian compact x y)
    (a b : Homogeneous) :
    crossPole compact (g.mulVec a) (g.mulVec b) =
      star g.det • g.mulVec (crossPole compact a b) := by
  have hinj : Function.Injective g.mulVec := by
    intro x y hxy
    apply right_nondegenerate compact
    intro z
    rw [← hg z x, ← hg z y, hxy]
  have hsurj : Function.Surjective g.mulVec :=
    (LinearMap.injective_iff_surjective (f := g.mulVecLin)).mp hinj
  apply right_nondegenerate compact
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [corrected_riesz, volume_mulVec]
  simpa [hg, corrected_riesz] using
    (signedHermitian_smul compact (1 : ℂ) (star g.det)
      (g.mulVec x) (g.mulVec (crossPole compact a b))).symm

/-- Pole for the volume form ν(a,b,x)=λ det[a,b,x]. -/
def scaledCrossPole (compact : Bool) (volumeScale : ℂ) (a b : Homogeneous) : Homogeneous :=
  star volumeScale • crossPole compact a b

theorem scaled_riesz (compact : Bool) (volumeScale : ℂ) (a b x : Homogeneous) :
    signedHermitian compact x (scaledCrossPole compact volumeScale a b) =
      volumeScale * Matrix.det ![a, b, x] := by
  simpa [scaledCrossPole, corrected_riesz] using
    signedHermitian_smul compact (1 : ℂ) (star volumeScale) x (crossPole compact a b)

theorem scaled_riesz_exists_unique (compact : Bool) (volumeScale : ℂ)
    (a b : Homogeneous) :
    ∃! p : Homogeneous, ∀ x : Homogeneous,
      signedHermitian compact x p = volumeScale * Matrix.det ![a, b, x] := by
  refine ⟨scaledCrossPole compact volumeScale a b, scaled_riesz compact volumeScale a b, ?_⟩
  intro p hp
  exact right_nondegenerate compact fun x =>
    (hp x).trans (scaled_riesz compact volumeScale a b x).symm

/-- For the chosen standard signed-unit basis, cν is exactly normSq volumeScale. -/
theorem scaled_mixed_lagrange (compact : Bool) (volumeScale : ℂ) (a b c d : Homogeneous) :
    signedHermitian compact (scaledCrossPole compact volumeScale a b)
      (scaledCrossPole compact volumeScale c d) =
      (Complex.normSq volumeScale : ℂ) *
        star (signedHermitian compact a c * signedHermitian compact b d -
          signedHermitian compact a d * signedHermitian compact b c) := by
  rw [scaledCrossPole, scaledCrossPole, signedHermitian_smul, mixed_lagrange]
  simp only [star_star]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

theorem scaled_self_lagrange (compact : Bool) (volumeScale : ℂ) (a b : Homogeneous) :
    signedHermitian compact (scaledCrossPole compact volumeScale a b)
      (scaledCrossPole compact volumeScale a b) =
      (Complex.normSq volumeScale : ℂ) *
        (signedHermitian compact a a * signedHermitian compact b b -
          signedHermitian compact a b * signedHermitian compact b a) := by
  rw [scaled_mixed_lagrange]
  simp only [star_sub, StarMul.star_mul, ← signedHermitian_swap]
  ring

theorem scaled_crossPole_ne_zero_iff (compact : Bool) (volumeScale : ℂ) (hscale : volumeScale ≠ 0)
    (a b : Homogeneous) :
    scaledCrossPole compact volumeScale a b ≠ 0 ↔ LinearIndependent ℂ ![a, b] := by
  simp [scaledCrossPole, hscale, crossPole_ne_zero_iff]

/-- No vector represents the coordinate-linear functional in the wrong slot. -/
theorem original_orientation_impossible (compact : Bool) :
    ¬ ∃ p : Homogeneous, ∀ x : Homogeneous,
      signedHermitian compact p x = x 2 := by
  rintro ⟨p, hp⟩
  have h1 := hp ![0, 0, 1]
  have hi := hp ![0, 0, Complex.I]
  have hscale := signedHermitian_smul compact (1 : ℂ) Complex.I p ![0, 0, 1]
  have hvec : Complex.I • (![0, 0, 1] : Homogeneous) = ![0, 0, Complex.I] := by
    ext i
    fin_cases i <;> simp
  rw [one_smul, hvec] at hscale
  simp only [one_mul] at hscale
  rw [hi, h1] at hscale
  have hbad : Complex.I = -Complex.I := by simpa using hscale
  have him := congrArg Complex.im hbad
  norm_num at him

/-- Formal counterexample to the manuscript equation, with ν the standard volume. -/
theorem original_riesz_false (compact : Bool) :
    ¬ ∃ p : Homogeneous, ∀ x : Homogeneous,
      signedHermitian compact p x =
        Matrix.det ![(![1, 0, 0] : Homogeneous), ![0, 1, 0], x] := by
  intro hp
  apply original_orientation_impossible compact
  rcases hp with ⟨p, hp⟩
  exact ⟨p, fun x => by simpa [Matrix.det_fin_three] using hp x⟩

end Concise.CrossPole
