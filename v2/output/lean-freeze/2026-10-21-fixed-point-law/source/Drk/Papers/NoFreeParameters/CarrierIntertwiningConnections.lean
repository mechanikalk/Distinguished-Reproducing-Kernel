import Drk.Papers.NoFreeParameters.ReturnConstructionConnections
import Drk.Papers.NoFreeParameters.DeterminantEulerReturn

/-!
Transfer the existing quadratic to an actual invariant carrier of the SAME
operator. An injective real-linear carrier map and its computed intertwining
identity replace a separately supplied abstract algebra representation. Neither
surjectivity onto the RKHS nor a finite-dimensional RKHS is requested.

The carrier map and the generator identity remain explicit construction data.
The dimension theorem also uses trace balance of the same single commutator;
this file does not assert that structural closure supplies those identities.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CarrierIntertwiningConnections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

/-- A polynomial quadratic passes to the same operator's injectively embedded
invariant carrier. The map need not exhaust the ambient space. -/
-- Review role: BRIDGE | CarrierIntertwiningConnections.quadratic_of_injective_intertwiner
theorem quadratic_of_injective_intertwiner
    (Q : H →L[ℂ] H) (q : Matrix n n ℂ) (c : ℝ)
    (hquad : Q * Q = (c : ℂ) • 1)
    (j : (n → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hintertwine : ∀ v, Q (j v) = j (q.mulVec v)) : q * q = (c : ℂ) • 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply hj
  rw [← Matrix.mulVec_mulVec, ← hintertwine, ← hintertwine]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcv : (c : ℂ) • v = c • v := IsScalarTower.algebraMap_smul ℂ c v
  rw [hcv, map_smul]
  change (Q * Q) (j v) = c • j v
  rw [hquad]
  rfl

variable [CompleteSpace H]

/-- Reuse the frequency and quadratic already obtained by the joint-return
theorem. No matrix quadratic, new frequency or algebra homomorphism is input. -/
-- Review role: BRIDGE | CarrierIntertwiningConnections.quadratic_of_scalar_conclusions
theorem quadratic_of_scalar_conclusions
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (q : Matrix n n ℂ) (j : (n → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hintertwine : ∀ v, Q (j v) = j (q.mulVec v)) :
    q * q = ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) • 1 := by
  apply quadratic_of_injective_intertwiner Q q _ _ j hj hintertwine
  simpa only [C7Euler.returnFrequency, Complex.ofReal_neg] using h.2.2.choose_spec.2.1

/-- On a full positive-dimensional carrier, the inherited nonzero quadratic
and trace balance select dimension two when its computed generator is one
tangent commutator. The carrier intertwining is the actual operator identity;
an abstract representation and a separate matrix quadratic are unnecessary. -/
-- Review role: ALTERNATIVE | CarrierIntertwiningConnections.dimension_two_of_intertwined_commutator
theorem dimension_two_of_intertwined_commutator
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (u v : Fin (m + 1) → ℂ)
    (j : (Fin (m + 1) → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hintertwine : ∀ x, Q (j x) =
      j ((CommutatorSelection.tangentGenerator u v).mulVec x))
    (htrace : (CommutatorSelection.tangentGenerator u v).trace = 0) : m + 1 = 2 := by
  have hquad := quadratic_of_scalar_conclusions h _ j hj hintertwine
  have hc : ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2
      (ne_of_gt (C7Euler.returnFrequency_pos h)))
  exact ReturnConstructionConnections.dimension_two_of_positive_commutator
    u v _ hc htrace hquad

/-- For the already calculated balanced commutator, trace balance is a
theorem. Its actual carrier intertwining and the existing quadratic suffice;
no determinant-output, trace or abstract representation premise is needed. -/
-- Review role: ALTERNATIVE | CarrierIntertwiningConnections.dimension_two_of_intertwined_balanced_generator
theorem dimension_two_of_intertwined_balanced_generator
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (j : (Fin (m + 2) → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hintertwine : ∀ x, Q (j x) =
      j ((C7Euler.returnFrequency h • DeterminantEulerReturn.generator m).mulVec x)) :
    m + 2 = 2 := by
  have hquad := quadratic_of_scalar_conclusions h _ j hj hintertwine
  have hw := pow_ne_zero 2 (ne_of_gt (C7Euler.returnFrequency_pos h))
  have hsquare : DeterminantEulerReturn.generator m *
      DeterminantEulerReturn.generator m = -1 := by
    apply (smul_right_inj hw).mp
    calc
      (C7Euler.returnFrequency h ^ 2) •
          (DeterminantEulerReturn.generator m * DeterminantEulerReturn.generator m) =
          (C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) *
            (C7Euler.returnFrequency h • DeterminantEulerReturn.generator m) := by
        simp [smul_smul, pow_two]
      _ = (-(C7Euler.returnFrequency h ^ 2) : ℝ) • 1 := by
        exact hquad.trans (by ext i j; simp [Complex.real_smul])
      _ = (C7Euler.returnFrequency h ^ 2) •
          (-1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) := by simp
  apply CommutatorSelection.dimension_two
    (DeterminantEulerReturn.firstVector m) (DeterminantEulerReturn.secondVector m)
    (-1 : ℂ) (by norm_num)
  · rw [DeterminantEulerReturn.generator_single_commutator,
      DeterminantEulerReturn.generator_trace]
  · rw [DeterminantEulerReturn.generator_single_commutator]
    simpa using hsquare

end Drk.FPL.CarrierIntertwiningConnections
