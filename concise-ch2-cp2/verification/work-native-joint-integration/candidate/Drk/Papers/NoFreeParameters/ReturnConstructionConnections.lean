import Drk.Papers.NoFreeParameters.CommutatorSelection

/-!
Connect the actual return to the exponential of the SAME represented generated
algebra. The existing scalar conclusions supply the quadratic and its already
chosen frequency. The flow's value and derivative are calculated, not inputs.
No new frequency, covariance, or dimension-at-least-two assumption is supplied.
The actual determinant output and single-commutator identity remain explicit
construction identities; neither follows just from the structural datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ReturnConstructionConnections

open Drk.DRK Filter Topology
open scoped Matrix.Norms.Elementwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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
local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal
local instance (Q : H →L[ℂ] H) : NormedRing (Algebra.adjoin ℝ {Q}) := Subalgebra.normedRing _
local instance (Q : H →L[ℂ] H) : NormedAlgebra ℝ (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.toNormedAlgebra _
local instance (Q : H →L[ℂ] H) : Module ℝ (Algebra.adjoin ℝ {Q}) :=
  inferInstanceAs (Module ℝ (Algebra.adjoin ℝ {Q}).toSubmodule)
local instance (Q : H →L[ℂ] H) : IsTopologicalRing (Algebra.adjoin ℝ {Q}) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix representation of the already generated operator exponential.
The inclusion into the original operator algebra is connected by the existing
`ReturnSupplierBridge.generated_flow_eq`; no second evolution is introduced. -/
-- Review role: SUPPORT | ReturnConstructionConnections.representedFlow
def representedFlow (Q : H →L[ℂ] H)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ρ (NormedSpace.exp (t • (⟨Q, Algebra.subset_adjoin (by simp)⟩ : Algebra.adjoin ℝ {Q})))

/-- Use the frequency already selected from the existing scalar conclusions. -/
-- Review role: BRIDGE | ReturnConstructionConnections.representedFlow_formula
theorem representedFlow_formula {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix n n ℂ) (t : ℝ) :
    representedFlow Q ρ t =
      Real.cos (t * C7Euler.returnFrequency h) • (1 : Matrix n n ℂ) +
      (Real.sin (t * C7Euler.returnFrequency h) * (C7Euler.returnFrequency h)⁻¹) •
        ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ := by
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hq : q * q = (-(C7Euler.returnFrequency h ^ 2)) • 1 :=
    Subtype.ext (C7Euler.returnFrequency_square h)
  unfold representedFlow
  rw [ConjunctiveReturn.exponential_formula q (C7Euler.returnFrequency_pos h) hq]
  simp only [map_add, map_smul, map_one, ConjunctiveReturn.normalized, smul_smul]
  rfl

omit [CompleteSpace H] in
/-- The initial value is computed from the represented exponential. -/
-- Review role: BRIDGE | ReturnConstructionConnections.representedFlow_zero
theorem representedFlow_zero (Q : H →L[ℂ] H)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix n n ℂ) : representedFlow Q ρ 0 = 1 := by
  unfold representedFlow
  have hz : (0 : ℝ) • (⟨Q, Algebra.subset_adjoin (by simp)⟩ : Algebra.adjoin ℝ {Q}) = 0 := by
    apply Subtype.ext
    exact zero_smul ℝ Q
  rw [hz, NormedSpace.exp_zero, map_one]

/-- The derivative is the representation of the SAME Q, with no separate
flow-derivative assumption or arbitrary frequency. -/
-- Review role: BRIDGE | ReturnConstructionConnections.representedFlow_hasDerivAt_zero
theorem representedFlow_hasDerivAt_zero {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix n n ℂ) :
    HasDerivAt (representedFlow Q ρ) (ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩) 0 := by
  have hc := ((hasDerivAt_id (0 : ℝ)).mul_const (C7Euler.returnFrequency h)).cos
  have hs := (((hasDerivAt_id (0 : ℝ)).mul_const (C7Euler.returnFrequency h)).sin).mul_const
    (C7Euler.returnFrequency h)⁻¹
  have hd := (hc.smul_const (1 : Matrix n n ℂ)).add
    (hs.smul_const (ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩))
  have hfun : representedFlow Q ρ = fun t =>
      Real.cos (t * C7Euler.returnFrequency h) • (1 : Matrix n n ℂ) +
      (Real.sin (t * C7Euler.returnFrequency h) * (C7Euler.returnFrequency h)⁻¹) •
        ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ := funext (representedFlow_formula h ρ)
  rw [hfun]
  simpa [ne_of_gt (C7Euler.returnFrequency_pos h)] using hd

/-- The existing quadratic is carried through the same algebra representation. -/
-- Review role: BRIDGE | ReturnConstructionConnections.represented_quadratic_of_scalar_conclusions
theorem represented_quadratic_of_scalar_conclusions
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b)
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix n n ℂ) :
    ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ * ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ =
      ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) • 1 := by
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hq : q * q = (-(C7Euler.returnFrequency h ^ 2)) • 1 :=
    Subtype.ext (C7Euler.returnFrequency_square h)
  have hm := congrArg ρ hq
  simpa only [map_mul, map_smul, map_one] using hm


/-- Positive complex dimension suffices; trace balance and the same nonzero
quadratic exclude the one-dimensional candidate as part of the proof. -/
-- Review role: ALTERNATIVE | ReturnConstructionConnections.dimension_two_of_positive_commutator
theorem dimension_two_of_positive_commutator {m : ℕ}
    (u v : Fin (m + 1) → ℂ) (c : ℂ) (hc : c ≠ 0)
    (htrace : (CommutatorSelection.tangentGenerator u v).trace = 0)
    (hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = c • 1) : m + 1 = 2 := by
  have hle := CommutatorSelection.dimension_le_two u v c hc htrace hquad
  simp only [Fintype.card_fin] at hle
  cases m with
  | zero =>
    have hz : CommutatorSelection.tangentGenerator u v (0 : Fin 1) 0 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using htrace
    have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hquad
    have hbad : (0 : ℂ) = c := by
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, hz] using hentry
    exact False.elim (hc hbad.symm)
  | succ m => omega

/-- A combined endpoint for one actual construction. Its existing scalar
conclusions generate the flow, initial value, derivative, and quadratic.
Actual exact return supplies determinant one and trace balance. Only the
computed commutator identity, actual determinant-output formula, and admitted
parameter family remain as construction connections. No separate frequency,
U, hzero, hderiv, hquad, htrace, covariance, or a lower bound of two is supplied. -/
-- Review role: ALTERNATIVE | ReturnConstructionConnections.dimension_two_of_actual_represented_return
theorem dimension_two_of_actual_represented_return
    {Kernel State : Type*} [AddCommGroup Kernel] [Module ℂ Kernel]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {Q : H →L[ℂ] H} {seed : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q seed a b) {m : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (u v : Fin (m+1) → ℂ)
    (hcomm : ρ ⟨Q, Algebra.subset_adjoin (by simp)⟩ = CommutatorSelection.tangentGenerator u v)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t))
    (houtput : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ next,
      P.action (γ t) = some ((representedFlow Q ρ t).det • P.kernel, next)) : m + 1 = 2 := by
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (representedFlow Q ρ t).det = 1 := by
    filter_upwards [hadm, houtput] with t ht hout
    obtain ⟨next, hnext⟩ := hout
    exact DeterminantConnections.determinant_one_of_admitted_output P D B _ ht hnext
  have htrace := TraceReturn.trace_zero_of_determinant_one _ _
    (representedFlow_zero Q ρ) (representedFlow_hasDerivAt_zero h ρ) hdet
  have hquad := represented_quadratic_of_scalar_conclusions h ρ
  rw [hcomm] at htrace hquad
  have hc : ((-(C7Euler.returnFrequency h ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (C7Euler.returnFrequency_pos h)))
  exact dimension_two_of_positive_commutator u v _ hc htrace hquad

end Drk.FPL.ReturnConstructionConnections
