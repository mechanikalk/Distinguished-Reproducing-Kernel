import Drk.Papers.NoFreeParameters.PhaseResponseSelection

/-!
A finite evaluation obstruction for phase-indexed sections. The witness uses
the raw values at one test point and at the origin, so it cancels a common
section-line multiplier without dividing by either value or normalizing a
returned section. No differentiability or kernel-section output formula is
required.

In dimension greater than two a diagonal unitary can fix both a coordinate
anchor and a second coordinate test line while carrying any unit determinant
phase. Calculated weighted covariance then forces the witness to vanish.
A nonzero witness at that test line selects dimension two. Covariance and
nonzero actual response remain explicit construction obligations; no generic
admission or universal DRK successor is asserted here.
-/

noncomputable section
namespace Drk.FPL.FinitePhaseObstruction

open Matrix SymmetricCandidateStates

/-- A two-evaluation comparison retaining the raw scalar weights of both sections. -/
-- Review role: SUPPORT | FinitePhaseObstruction.phaseWitness
def phaseWitness {n : ℕ} (f : ℂ → Vec n → ℂ) (η δ : ℂ) (z : Vec n) : ℂ :=
  f η z * f δ 0 - f δ z * f η 0

/-- The same calculated line multiplier applies at every evaluation point.
It may depend on the unitary and input phase. No nonzero multiplier premise
is needed for the finite obstruction. -/
-- Review role: SUPPORT | FinitePhaseObstruction.WeightedPhaseCovariant
def WeightedPhaseCovariant {n : ℕ} (a : Fin n) (f : ℂ → Vec n → ℂ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℂ,
    U.conjTranspose * U = 1 →
    U.mulVec (coordinateAnchor a) = coordinateAnchor a →
    ∀ δ : ℂ, ‖δ‖ = 1 →
      ∃ χ : ℂ, ∀ z : Vec n,
        f (U.det * δ) z = χ * f δ (U.conjTranspose.mulVec z)

/-- A common multiplier at the two tested points cancels, including when a
section vanishes at the origin. No raw section is divided by a scalar. -/
-- Review role: BRIDGE | FinitePhaseObstruction.phaseWitness_eq_zero_of_common_multiplier
theorem phaseWitness_eq_zero_of_common_multiplier {n : ℕ}
    (f : ℂ → Vec n → ℂ) (η δ : ℂ) (z : Vec n) (χ : ℂ)
    (hz : f η z = χ * f δ z) (hzero : f η 0 = χ * f δ 0) :
    phaseWitness f η δ z = 0 := by
  rw [phaseWitness, hz, hzero]
  ring

/-- Rescaling either entire section retains both factors in the raw witness. -/
-- Review role: BRIDGE | FinitePhaseObstruction.phaseWitness_weighted
theorem phaseWitness_weighted {n : ℕ} (f : ℂ → Vec n → ℂ)
    (c : ℂ → ℂ) (η δ : ℂ) (z : Vec n) :
    phaseWitness (fun θ x => c θ * f θ x) η δ z =
      c η * c δ * phaseWitness f η δ z := by
  simp only [phaseWitness]
  ring

/-- Three coordinates suffice to change determinant phase while fixing two
specified coordinate anchors. The matrix and every required identity are
constructed here; no generic stabilizer hypothesis is assumed. -/
-- Review role: BRIDGE | FinitePhaseObstruction.exists_unitary_fixing_two_coordinates
theorem exists_unitary_fixing_two_coordinates {n : ℕ} (hn : 2 < n)
    (a b : Fin n) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = ζ ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      U.mulVec (coordinateAnchor b) = coordinateAnchor b := by
  classical
  obtain ⟨c, hca, hcb⟩ := Fin.exists_ne_and_ne_of_two_lt a b hn
  have hζSq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hζstar : star ζ * ζ = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hζSq
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def,
      Complex.ofReal_one] using h
  let d : Fin n → ℂ := fun i => if i = c then ζ else 1
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hfix (j : Fin n) (hj : j ≠ c) :
      U.mulVec (coordinateAnchor j) = coordinateAnchor j := by
    funext i
    change (Matrix.diagonal d).mulVec (Pi.single j (1 : ℂ)) i =
      (Pi.single j (1 : ℂ) : Fin n → ℂ) i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = j
    · subst i
      simp [d, hj]
    · simp [hi]
  refine ⟨U, ?_, ?_, hfix a hca.symm, hfix b hcb.symm⟩
  · change (Matrix.diagonal d).conjTranspose * Matrix.diagonal d = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hd : (fun i => star (d i) * d i) = fun _ => (1 : ℂ) := by
      funext i
      dsimp [d]
      by_cases hi : i = c
      · simpa only [if_pos hi] using hζstar
      · simp [hi]
    change Matrix.diagonal (fun i => star (d i) * d i) = 1
    rw [hd, Matrix.diagonal_one]
  · change (Matrix.diagonal d).det = ζ
    rw [Matrix.det_diagonal]
    simp [d]

/-- In higher dimension, the finite comparison vanishes on every coordinate
test line under the calculated weighted section covariance. -/
-- Review role: ALTERNATIVE | FinitePhaseObstruction.phaseWitness_eq_zero_of_two_lt
theorem phaseWitness_eq_zero_of_two_lt {n : ℕ} (hn : 2 < n)
    (a b : Fin n) (f : ℂ → Vec n → ℂ) (hcov : WeightedPhaseCovariant a f)
    {η δ : ℂ} (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (r : ℂ) :
    phaseWitness f η δ (r • coordinateAnchor b) = 0 := by
  have hδ0 : δ ≠ 0 := by
    intro hz
    simp [hz] at hδ
  have hphaseNorm : ‖η / δ‖ = 1 := by simp [hη, hδ]
  obtain ⟨U, hU, hdet, hfixa, hfixb⟩ :=
    exists_unitary_fixing_two_coordinates hn a b (η / δ) hphaseNorm
  have hphase : U.det * δ = η := by
    rw [hdet]
    exact div_mul_cancel₀ η hδ0
  have hfixz : U.mulVec (r • coordinateAnchor b) = r • coordinateAnchor b := by
    rw [Matrix.mulVec_smul, hfixb]
  have hback : U.conjTranspose.mulVec (r • coordinateAnchor b) =
      r • coordinateAnchor b := by
    calc
      _ = U.conjTranspose.mulVec (U.mulVec (r • coordinateAnchor b)) :=
        congrArg U.conjTranspose.mulVec hfixz.symm
      _ = _ := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  obtain ⟨χ, hχ⟩ := hcov U hU hfixa δ hδ
  rw [hphase] at hχ
  apply phaseWitness_eq_zero_of_common_multiplier f η δ _ χ
  · simpa only [hback] using hχ (r • coordinateAnchor b)
  · simpa only [Matrix.mulVec_zero] using hχ 0

/-- A nonzero finite witness on a distinct coordinate line selects dimension
two. Distinct coordinates exclude dimension one; all other hypotheses are
the actual phase covariance and the calculated two-evaluation inequality. -/
-- Review role: ALTERNATIVE | FinitePhaseObstruction.dimension_two_of_phaseWitness
theorem dimension_two_of_phaseWitness {n : ℕ} (a b : Fin n) (hba : b ≠ a)
    (f : ℂ → Vec n → ℂ) (hcov : WeightedPhaseCovariant a f)
    {η δ : ℂ} (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (r : ℂ)
    (hne : phaseWitness f η δ (r • coordinateAnchor b) ≠ 0) : n = 2 := by
  have hle : n ≤ 2 := by
    by_contra! hn
    exact hne (phaseWitness_eq_zero_of_two_lt hn a b f hcov hη hδ r)
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 a
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    exact hba (Subsingleton.elim _ _)
  omega

end Drk.FPL.FinitePhaseObstruction
