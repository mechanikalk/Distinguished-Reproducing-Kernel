import Concise.HermitianCycles

/-!
Read-only audit draft for a source correction, not a proof of the original claim.

The manuscript `algebraic/compact-dual-invariants/tex/main.tex:4501` places the
variable in the conjugate-linear slot while equating the result to a complex
linear volume form.  This draft proves the corrected orientation and disproves
the printed orientation on the first two standard basis vectors, for both signs.

The witness agrees, in the compact case, with the historical starred cross
product in `Stage3InvolutivePhaseQuotient.lean:5342`.  No source or axiom is
imported from that historical file.
-/

noncomputable section

namespace Concise.CrossPoleCorrectionDraft

open Matrix
open Concise.HermitianCycles

/-- Coordinate alternating product, avoiding a new build dependency in this draft. -/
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

end Concise.CrossPoleCorrectionDraft
