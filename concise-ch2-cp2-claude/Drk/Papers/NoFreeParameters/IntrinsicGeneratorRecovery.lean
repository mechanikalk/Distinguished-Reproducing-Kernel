import Drk.Papers.NoFreeParameters.ReturnReconstruction

/-!
Invert the full intrinsic tangent action Q = A + trace(A) I. The trace
correction is retained throughout; the recovered pair block is not Q itself.
For an already specified return R with scalar Hermitian part a I, its recovered
pair block is R - ((trace(R) + a)/(n+1)) I. These are algebraic recovery
identities. A factorization of that same matrix as u v† - v u† remains an
explicit construction identity, rather than a consequence asserted from
exact kernel return alone.
-/

noncomputable section
namespace Drk.FPL.IntrinsicGeneratorRecovery

open Matrix ReturnReconstruction BackwardReturnSelection Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Recover the upper stabilizer block from the full intrinsic tangent action. -/
def traceReduced (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  Q - (Q.trace / ((Fintype.card n : ℂ) + 1)) • 1

omit [DecidableEq n] in
private theorem dimension_shift_ne_zero : ((Fintype.card n : ℂ) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (Fintype.card n)

-- Review role: SUPPORT | IntrinsicGeneratorRecovery.traceReduced_trace
theorem traceReduced_trace (Q : Matrix n n ℂ) :
    (traceReduced Q).trace = Q.trace / ((Fintype.card n : ℂ) + 1) := by
  simp only [traceReduced, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  field_simp
  ring

/-- Restoring the distinguished-line trace contribution recovers the same Q. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.restore_traceReduced
theorem restore_traceReduced (Q : Matrix n n ℂ) :
    traceReduced Q + (traceReduced Q).trace • 1 = Q := by
  rw [traceReduced_trace]
  simp [traceReduced]

-- Review role: SUPPORT | IntrinsicGeneratorRecovery.traceReduced_injective
theorem traceReduced_injective : Function.Injective (traceReduced (n := n)) := by
  intro Q₁ Q₂ h
  calc
    Q₁ = traceReduced Q₁ + (traceReduced Q₁).trace • 1 := (restore_traceReduced Q₁).symm
    _ = traceReduced Q₂ + (traceReduced Q₂).trace • 1 := by rw [h]
    _ = Q₂ := restore_traceReduced Q₂

/-- Inverting a calculated tangent commutator recovers its original pair block. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.traceReduced_tangentGenerator
theorem traceReduced_tangentGenerator (u v : n → ℂ) :
    traceReduced (CommutatorSelection.tangentGenerator u v) =
      CommutatorSelection.pairBlock u v := by
  unfold traceReduced
  rw [CommutatorSelection.tangent_trace]
  rw [mul_div_cancel_left₀ _ (dimension_shift_ne_zero (n := n))]
  simp [CommutatorSelection.tangentGenerator]

omit [Fintype n] [DecidableEq n] in
/-- A real response coefficient is absorbed into the original first member
of the pair, without choosing unrelated displacement vectors. -/
-- Review role: SUPPORT | IntrinsicGeneratorRecovery.pairBlock_real_smul
theorem pairBlock_real_smul (u v : n → ℂ) (b : ℝ) :
    CommutatorSelection.pairBlock (b • u) v = (b : ℂ) • CommutatorSelection.pairBlock u v := by
  ext i j
  simp [CommutatorSelection.pairBlock, Complex.real_smul]
  ring

-- Review role: SUPPORT | IntrinsicGeneratorRecovery.tangentGenerator_real_smul
theorem tangentGenerator_real_smul (u v : n → ℂ) (b : ℝ) :
    CommutatorSelection.tangentGenerator (b • u) v =
      (b : ℂ) • CommutatorSelection.tangentGenerator u v := by
  simp only [CommutatorSelection.tangentGenerator, pairBlock_real_smul, Matrix.trace_smul,
    smul_add, smul_smul, smul_eq_mul]

/-- The full intrinsic-generator identity is equivalent to a factorization of
its uniquely recovered pair block; no trace-zero replacement is used. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.tangentGenerator_iff_traceReduced
theorem tangentGenerator_iff_traceReduced (Q : Matrix n n ℂ) (u v : n → ℂ) :
    Q = CommutatorSelection.tangentGenerator u v ↔
      traceReduced Q = CommutatorSelection.pairBlock u v := by
  constructor
  · intro h
    rw [h, traceReduced_tangentGenerator]
  · intro h
    calc
      Q = traceReduced Q + (traceReduced Q).trace • 1 := (restore_traceReduced Q).symm
      _ = CommutatorSelection.tangentGenerator u v := by
        rw [h]
        rfl

-- Review role: SUPPORT | IntrinsicGeneratorRecovery.traceReduced_smul
theorem traceReduced_smul (Q : Matrix n n ℂ) (b : ℂ) :
    traceReduced (b • Q) = b • traceReduced Q := by
  simp only [traceReduced, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 1
  congr 1
  ring

-- Review role: SUPPORT | IntrinsicGeneratorRecovery.traceReduced_sub_scalar
theorem traceReduced_sub_scalar (R : Matrix n n ℂ) (a : ℂ) :
    traceReduced (R - a • 1) =
      R - ((R.trace + a) / ((Fintype.card n : ℂ) + 1)) • 1 := by
  have hcoeff : a + (R.trace - a * (Fintype.card n : ℂ)) /
      ((Fintype.card n : ℂ) + 1) =
      (R.trace + a) / ((Fintype.card n : ℂ) + 1) := by
    field_simp
    ring
  simp only [traceReduced, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  rw [sub_sub, ← add_smul, hcoeff]

/-- Compute the pair block directly from the already specified return R.
The a in the numerator is a single copy, not a times the dimension. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.recovered_pairBlock_formula
theorem recovered_pairBlock_formula (R : Matrix n n ℂ) (a : ℝ)
    (hself : selfPart R = (a : ℂ) • 1) :
    traceReduced (skewPart R) =
      R - ((R.trace + (a : ℂ)) / ((Fintype.card n : ℂ) + 1)) • 1 := by
  have hskew : skewPart R = R - (a : ℂ) • 1 := by
    calc
      skewPart R = (selfPart R + skewPart R) - selfPart R := by abel
      _ = R - (a : ℂ) • 1 := by rw [parts_sum, hself]
  rw [hskew, traceReduced_sub_scalar]

/-- For the specified full intrinsic generator, recovery yields b times its
pair block. This does not reconstruct an unrelated logarithm of R. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.recovered_pairBlock_twoTerm
theorem recovered_pairBlock_twoTerm (u v : n → ℂ) (a b : ℝ) :
    traceReduced (skewPart (twoTerm (CommutatorSelection.tangentGenerator u v) a b)) =
      (b : ℂ) • CommutatorSelection.pairBlock u v := by
  rw [skewPart_twoTerm _ (KernelJetGenerator.tangentGenerator_skew u v),
    traceReduced_smul, traceReduced_tangentGenerator]

-- Review role: BRIDGE | IntrinsicGeneratorRecovery.recovered_pairBlock_twoTerm_factored
theorem recovered_pairBlock_twoTerm_factored (u v : n → ℂ) (a b : ℝ) :
    traceReduced (skewPart (twoTerm (CommutatorSelection.tangentGenerator u v) a b)) =
      CommutatorSelection.pairBlock (b • u) v := by
  rw [recovered_pairBlock_twoTerm, pairBlock_real_smul]

/-- A specified return has the specified full two-term generator exactly
when its self part and its recovered pair block have these values. -/
-- Review role: BRIDGE | IntrinsicGeneratorRecovery.twoTerm_iff_recovered_pairBlock
theorem twoTerm_iff_recovered_pairBlock (R : Matrix n n ℂ)
    (u v : n → ℂ) (a b : ℝ) :
    R = twoTerm (CommutatorSelection.tangentGenerator u v) a b ↔
      selfPart R = (a : ℂ) • 1 ∧
        traceReduced (skewPart R) = (b : ℂ) • CommutatorSelection.pairBlock u v := by
  constructor
  · intro h
    rw [h]
    exact ⟨selfPart_twoTerm _ (KernelJetGenerator.tangentGenerator_skew u v) a b,
      recovered_pairBlock_twoTerm u v a b⟩
  · rintro ⟨hself, hpair⟩
    have hskew : skewPart R = (b : ℂ) • CommutatorSelection.tangentGenerator u v := by
      apply traceReduced_injective
      rw [traceReduced_smul, traceReduced_tangentGenerator]
      exact hpair
    calc
      R = selfPart R + skewPart R := (parts_sum R).symm
      _ = twoTerm (CommutatorSelection.tangentGenerator u v) a b := by
        rw [hself, hskew]
        rfl

/-- The reverse selection endpoint keeps the trace-corrected generator.
The remaining factorization concerns the calculated block of this same R. -/
-- Review role: ALTERNATIVE | IntrinsicGeneratorRecovery.dimension_two_of_recovered_pairBlock
theorem dimension_two_of_recovered_pairBlock (compact : Bool) {m : ℕ}
    (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (a : ℝ)
    (u v : Fin (m + 2) → ℂ)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      KernelJetCarrier.kernel compact (m + 3) (R.mulVec z) (R.mulVec w) =
        KernelJetCarrier.kernel compact (m + 3) z w)
    (hne : skewPart R ≠ 0)
    (hself : selfPart R = (a : ℂ) • 1)
    (hpair : traceReduced (skewPart R) = CommutatorSelection.pairBlock u v) :
    m + 2 = 2 := by
  exact dimension_two_of_reconstructed_return compact R a u v hreturn hne hself
    ((tangentGenerator_iff_traceReduced _ u v).mpr hpair)

/-- State the same endpoint entirely in terms of the actual return matrix.
Its computed block, with the full trace correction, must factor as one pair. -/
-- Review role: ALTERNATIVE | IntrinsicGeneratorRecovery.dimension_two_of_return_block
theorem dimension_two_of_return_block (compact : Bool) {m : ℕ}
    (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (a : ℝ)
    (u v : Fin (m + 2) → ℂ)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      KernelJetCarrier.kernel compact (m + 3) (R.mulVec z) (R.mulVec w) =
        KernelJetCarrier.kernel compact (m + 3) z w)
    (hne : skewPart R ≠ 0)
    (hself : selfPart R = (a : ℂ) • 1)
    (hpair : R - ((R.trace + (a : ℂ)) / ((m + 2 : ℕ) + 1 : ℂ)) • 1 =
      CommutatorSelection.pairBlock u v) : m + 2 = 2 := by
  apply dimension_two_of_recovered_pairBlock compact R a u v hreturn hne hself
  simpa only [recovered_pairBlock_formula R a hself, Fintype.card_fin] using hpair

end Drk.FPL.IntrinsicGeneratorRecovery
