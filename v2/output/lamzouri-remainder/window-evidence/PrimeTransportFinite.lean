import PrimeTransportExponent

/-!
# Periods in projective coordinates over powers of three

The representative of an encoded point may change by a unit at every
iteration. A power of the matrix equal to the identity still forces a
return to the original point whenever the coordinates separate points
up to unit scaling.
-/

namespace CompactDualSpectrum.Transport

/-- The per-step units accumulate multiplicatively, independently of the matrix power. -/
theorem projective_mulVec_iterate {A R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (f : A → A) (v : A → ι → R) (M : Matrix ι ι R)
    (step : ∀ x, ∃ u : Rˣ, v (f x) = (u : R) • M.mulVec (v x))
    (x : A) (k : ℕ) : ∃ u : Rˣ, v (f^[k] x) = (u : R) • (M ^ k).mulVec (v x) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨w, hw⟩ := step (f^[k] x)
    refine ⟨w * u, ?_⟩
    rw [Function.iterate_succ_apply', hw, hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      smul_smul, Units.val_mul, pow_succ']

/-- A fixed invertible matrix on two projective coordinates modulo 3^(r+1)
forces every orbit to have a period dividing 48 * 3^r. -/
theorem finite_projective_period {A : Type*} (r : ℕ) (f : A → A)
    (v : A → Fin 2 → ZMod (3^(r+1)))
    (sep : ∀ x y, (∃ u : (ZMod (3^(r+1)))ˣ, v x = (u : ZMod (3^(r+1))) • v y) → x = y)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1)))) (hM : IsUnit M)
    (step : ∀ x, ∃ u : (ZMod (3^(r+1)))ˣ,
      v (f x) = (u : ZMod (3^(r+1))) • M.mulVec (v x))
    (x : A) : f^[48 * 3^r] x = x := by
  obtain ⟨u, hu⟩ := projective_mulVec_iterate f v M step x (48 * 3^r)
  rw [matrix_exponent r M hM, Matrix.one_mulVec] at hu
  exact sep _ _ ⟨u, hu⟩

#print axioms projective_mulVec_iterate
#print axioms finite_projective_period

end CompactDualSpectrum.Transport
