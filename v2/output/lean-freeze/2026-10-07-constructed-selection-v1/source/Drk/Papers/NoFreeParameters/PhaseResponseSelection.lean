import Drk.Papers.NoFreeParameters.SymmetricCandidateStates

/-!
Finite determinant-phase comparison for one coordinate anchor. Full unitary
covariance fixing that anchor forces the longitudinal output to be independent
of unit determinant phase. The difference of two phase outputs is therefore
transverse and fixed by the determinant-one anchor stabilizer. A nonzero
difference selects complex dimension two; in higher dimension all unit-phase
outputs agree.

These are conditional representation calculations. They do not infer covariance,
admission, or nonzero phase coupling from the full datum, and do not identify an
unspecified response with an actual successor. No derivative premise is used.
-/

noncomputable section
namespace Drk.FPL.PhaseResponseSelection

open Matrix SymmetricCandidateStates

/-- Covariance of the same phase-indexed vector readout under anchor-fixing unitaries. -/
-- Review role: SUPPORT | PhaseResponseSelection.PhaseCovariant
def PhaseCovariant {n : ℕ} (a : Fin n) (F : ℂ → Vec n) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℂ,
    U.conjTranspose * U = 1 →
    U.mulVec (coordinateAnchor a) = coordinateAnchor a →
    ∀ δ : ℂ, ‖δ‖ = 1 → F (U.det * δ) = U.mulVec (F δ)

/-- A unitary coordinate change transports unit determinant phases to unit phases. -/
-- Review role: SUPPORT | PhaseResponseSelection.unitary_det_norm
theorem unitary_det_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) : ‖U.det‖ = 1 := by
  have hd := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  have hn := congrArg norm hd
  simp only [norm_mul, norm_star, norm_one] at hn
  have hnonneg := norm_nonneg U.det
  nlinarith

/-- Change phase by eta/delta on one complementary coordinate, fixing the anchor
and the longitudinal coordinate of every vector. Two coordinates suffice. -/
-- Review role: SUPPORT | PhaseResponseSelection.exists_phase_transport_fixing_anchor
theorem exists_phase_transport_fixing_anchor {n : ℕ} (hn : 2 ≤ n) (a : Fin n)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧
      U.mulVec (coordinateAnchor a) = coordinateAnchor a ∧
      U.det * δ = η ∧ ∀ v : Vec n, U.mulVec v a = v a := by
  classical
  obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card
    (α := Fin n) (by simpa using (show 1 < n by omega)) a
  have hδ0 : δ ≠ 0 := by
    intro hz
    simp [hz] at hδ
  let c : ℂ := η / δ
  have hc : ‖c‖ = 1 := by simp [c, hδ, hη]
  have hcSq : Complex.normSq c = 1 := by
    rw [Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hcstar : star c * c = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hcSq
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def, Complex.ofReal_one] using h
  let d : Fin n → ℂ := fun i => if i = b then c else 1
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hdet : U.det = c := by
    change (Matrix.diagonal d).det = c
    rw [Matrix.det_diagonal]
    simp [d]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · change (Matrix.diagonal d).conjTranspose * Matrix.diagonal d = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hd : (fun i => star (d i) * d i) = fun _ => (1 : ℂ) := by
      funext i
      dsimp [d]
      by_cases hi : i = b
      · simpa only [if_pos hi] using hcstar
      · simp [hi]
    change Matrix.diagonal (fun i => star (d i) * d i) = 1
    rw [hd, Matrix.diagonal_one]
  · funext i
    change (Matrix.diagonal d).mulVec (Pi.single a (1 : ℂ)) i =
      (Pi.single a (1 : ℂ) : Fin n → ℂ) i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = a
    · subst i
      simp [d, Ne.symm hba]
    · simp [hi]
  · rw [hdet]
    exact div_mul_cancel₀ η hδ0
  · intro v
    change (Matrix.diagonal d).mulVec v a = v a
    rw [Matrix.mulVec_diagonal]
    simp [d, Ne.symm hba]

/-- Full anchor-stabilizer covariance fixes the longitudinal coordinate across unit phases. -/
-- Review role: BRIDGE | PhaseResponseSelection.phase_longitudinal_eq
theorem phase_longitudinal_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n)
    (F : ℂ → Vec n) (hcov : PhaseCovariant a F)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1) :
    F η a = F δ a := by
  obtain ⟨U, hU, hfix, hphase, hcoord⟩ :=
    exists_phase_transport_fixing_anchor hn a hδ hη
  have h := congrFun (hcov U hU hfix δ hδ) a
  rw [hphase, hcoord] at h
  exact h

/-- The finite difference of two unit-phase readouts has zero longitudinal coordinate. -/
-- Review role: BRIDGE | PhaseResponseSelection.phase_difference_transverse
theorem phase_difference_transverse {n : ℕ} (hn : 2 ≤ n) (a : Fin n)
    (F : ℂ → Vec n) (hcov : PhaseCovariant a F)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1) :
    (F η - F δ) a = 0 := by
  change F η a - F δ a = 0
  exact sub_eq_zero.mpr (phase_longitudinal_eq hn a F hcov hδ hη)

/-- Determinant-one anchor symmetries fix the same finite phase difference. -/
-- Review role: BRIDGE | PhaseResponseSelection.phase_difference_fixed
theorem phase_difference_fixed {n : ℕ} (a : Fin n)
    (F : ℂ → Vec n) (hcov : PhaseCovariant a F)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hfix : U.mulVec (coordinateAnchor a) = coordinateAnchor a) :
    U.mulVec (F η - F δ) = F η - F δ := by
  have hηfix := hcov U hU hfix η hη
  have hδfix := hcov U hU hfix δ hδ
  rw [hdet, one_mul] at hηfix hδfix
  rw [Matrix.mulVec_sub, ← hηfix, ← hδfix]

/-- One nonconstant finite unit-phase comparison selects dimension two.
The nonzero comparison and covariance remain explicit calculated inputs. -/
-- Review role: ALTERNATIVE | PhaseResponseSelection.dimension_two_of_nonconstant_phase
theorem dimension_two_of_nonconstant_phase {n : ℕ} (hn : 2 ≤ n) (a : Fin n)
    (F : ℂ → Vec n) (hcov : PhaseCovariant a F)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1) (hne : F η ≠ F δ) :
    n = 2 := by
  apply dimension_two_of_stabilizer_fixed_response a (F η - F δ)
    (phase_difference_transverse hn a F hcov hδ hη) (sub_ne_zero.mpr hne)
  intro U hU hdet hfix
  exact phase_difference_fixed a F hcov hδ hη U hU hdet hfix

/-- Higher-dimensional covariant vector readouts cannot depend on unit determinant phase. -/
-- Review role: ALTERNATIVE | PhaseResponseSelection.phase_independent_of_two_lt
theorem phase_independent_of_two_lt {n : ℕ} (hn : 2 < n) (a : Fin n)
    (F : ℂ → Vec n) (hcov : PhaseCovariant a F)
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1) :
    F η = F δ := by
  by_contra hne
  have hdim := dimension_two_of_nonconstant_phase (by omega) a F hcov hδ hη hne
  omega

end Drk.FPL.PhaseResponseSelection
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
