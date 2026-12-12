import Drk.Papers.NoFreeParameters.KernelReturnRigidity
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Work backwards from the proposed DRK return. A nontrivial real two-term
return, on the same complete carrier, forces the scalar quadratic from exact
kernel preservation. The quadratic is a conclusion, not an extra premise.

This conditional reconstruction does not identify an unspecified whole-state
action with this return, or infer a single bracket from kernel symmetry.
The original selection paths remain unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.BackwardReturnSelection

open KernelJetCarrier KernelJetGenerator
open Filter Topology
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One common real return on every vector of the existing carrier. -/
def twoTerm (q : Matrix n n ℂ) (a b : ℝ) : Matrix n n ℂ :=
  (a : ℂ) • 1 + (b : ℂ) • q

/-- The proposed return formula on the already constructed first jets. -/
-- Review role: BRIDGE | BackwardReturnSelection.twoTerm_jet
theorem twoTerm_jet (p : ℕ) (q : Matrix n n ℂ) (a b : ℝ) (v : n → ℂ) :
    KernelSectionTransport.pullback (twoTerm q a b) (jet p v) =
      a • jet p v + b • generator q (jet p v) := by
  rw [KernelSectionTransport.pullback_jet, generator_intertwines_jet]
  simp only [twoTerm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change jetMap p (a • v + b • q.mulVec v) =
    a • jetMap p v + b • jetMap p (q.mulVec v)
  rw [map_add, map_smul, map_smul]

/-- Faithful first jets identify the whole return matrix from this formula.
No assertion about the higher-degree section action is needed. -/
-- Review role: BRIDGE | BackwardReturnSelection.matrix_of_jet_return
theorem matrix_of_jet_return (p : ℕ) (hp : p ≠ 0)
    (R q : Matrix n n ℂ) (a b : ℝ)
    (hresponse : ∀ v, KernelSectionTransport.pullback R (jet p v) =
      a • jet p v + b • generator q (jet p v)) : R = twoTerm q a b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply jetMap_injective p hp
  change jet p (R.mulVec v) = jet p ((twoTerm q a b).mulVec v)
  rw [← KernelSectionTransport.pullback_jet, ← KernelSectionTransport.pullback_jet,
    hresponse, twoTerm_jet]

-- Review role: BRIDGE | BackwardReturnSelection.gram_identity
theorem gram_identity (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) (a b : ℝ) :
    (twoTerm q a b).conjTranspose * twoTerm q a b =
      ((a ^ 2 : ℝ) : ℂ) • 1 - ((b ^ 2 : ℝ) : ℂ) • (q * q) := by
  simp only [twoTerm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    hq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul]
  push_cast
  module

/-- The return forces its quadratic coefficient on the complete matrix. -/
-- Review role: BRIDGE | BackwardReturnSelection.quadratic_of_twoTerm_unitary
theorem quadratic_of_twoTerm_unitary (q : Matrix n n ℂ)
    (hq : q.conjTranspose = -q) {a b : ℝ} (hb : b ≠ 0)
    (hreturn : (twoTerm q a b).conjTranspose * twoTerm q a b = 1) :
    q * q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
  rw [gram_identity q hq] at hreturn
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hs : ((b ^ 2 : ℝ) : ℂ) • (q * q) = ((a ^ 2 - 1 : ℝ) : ℂ) • 1 := by
    have hh := eq_sub_of_add_eq (show
      ((b ^ 2 : ℝ) : ℂ) • (q * q) + 1 = ((a ^ 2 : ℝ) : ℂ) • 1 by
        simpa only [add_comm] using (sub_eq_iff_eq_add.mp hreturn).symm)
    simpa [sub_smul] using hh
  have hi := congrArg (fun M : Matrix n n ℂ => ((b : ℂ) ^ 2)⁻¹ • M) hs
  simpa [smul_smul, hbC, div_eq_mul_inv, mul_comm] using hi

/-- Exactness is equivalent to this quadratic for a nonzero mixed coefficient. -/
-- Review role: BRIDGE | BackwardReturnSelection.twoTerm_unitary_iff_quadratic
theorem twoTerm_unitary_iff_quadratic (q : Matrix n n ℂ)
    (hq : q.conjTranspose = -q) {a b : ℝ} (hb : b ≠ 0) :
    (twoTerm q a b).conjTranspose * twoTerm q a b = 1 ↔
      q * q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 := by
  refine ⟨quadratic_of_twoTerm_unitary q hq hb, ?_⟩
  intro hquad
  rw [gram_identity q hq, hquad, smul_smul, ← sub_smul]
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hc : ((a ^ 2 : ℝ) : ℂ) - ((b ^ 2 : ℝ) : ℂ) *
      (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
    ring
  rw [hc, one_smul]

/-- A nonzero skew response cannot have zero scalar square. -/
-- Review role: SUPPORT | BackwardReturnSelection.coefficient_ne_zero
theorem coefficient_ne_zero (q : Matrix n n ℂ)
    (hq : q.conjTranspose = -q) (hne : q ≠ 0) {c : ℂ}
    (hquad : q * q = c • 1) : c ≠ 0 := by
  intro hc
  apply hne
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [hq, neg_mul, hquad, hc, zero_smul, neg_zero]

/-- This backwards endpoint needs exact two-term return, not a supplied
carrier quadratic, determinant law, covariance or trace balance. -/
-- Review role: ALTERNATIVE | BackwardReturnSelection.dimension_two_of_twoTerm_unitary
theorem dimension_two_of_twoTerm_unitary {m : ℕ}
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : (twoTerm (CommutatorSelection.tangentGenerator u v) a b).conjTranspose *
      twoTerm (CommutatorSelection.tangentGenerator u v) a b = 1) : m + 2 = 2 := by
  have hq := tangentGenerator_skew u v
  have hquad := quadratic_of_twoTerm_unitary _ hq hb hreturn
  exact QuadraticCommutatorSelection.dimension_two u v _
    (coefficient_ne_zero _ hq hne hquad) hquad

/-- Literal local return of the same canonical kernel supplies the Gram law;
the full carrier quadratic is then obtained, rather than assumed. -/
-- Review role: BRIDGE | BackwardReturnSelection.quadratic_of_local_kernel_return
theorem quadratic_of_local_kernel_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p ((twoTerm q a b).mulVec z) ((twoTerm q a b).mulVec w) =
        kernel compact p z w) :
    q * q = (((a ^ 2 - 1) / b ^ 2 : ℝ) : ℂ) • 1 :=
  quadratic_of_twoTerm_unitary q hq hb
    (KernelReturnRigidity.unitary_of_local_kernel_return compact p hp _ hreturn)

/-- The same quadratic holds on every actual first kernel response. -/
-- Review role: BRIDGE | BackwardReturnSelection.jet_quadratic_of_local_kernel_return
theorem jet_quadratic_of_local_kernel_return (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : n → ℂ), ∀ᶠ w in 𝓝 (0 : n → ℂ),
      kernel compact p ((twoTerm q a b).mulVec z) ((twoTerm q a b).mulVec w) =
        kernel compact p z w) (v : n → ℂ) :
    generator q (generator q (jet p v)) = ((a ^ 2 - 1) / b ^ 2) • jet p v := by
  rw [generator_intertwines_jet, generator_intertwines_jet, Matrix.mulVec_mulVec,
    quadratic_of_local_kernel_return compact p hp q hq hb hreturn,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  have hs (r : ℝ) : (r : ℂ) • v = r • v := by
    ext i
    simp [Complex.real_smul]
  rw [hs]
  exact (jetMap p).map_smul ((a ^ 2 - 1) / b ^ 2) v

/-- Backwards selection with a specified single-bracket two-term return.
This has no separately supplied quadratic, metric, determinant, trace,
covariance, response-exhaustion or global-chart return hypothesis. -/
-- Review role: ALTERNATIVE | BackwardReturnSelection.dimension_two_of_local_kernel_return
theorem dimension_two_of_local_kernel_return (compact : Bool) {m : ℕ}
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) =
          kernel compact (m + 3) z w) : m + 2 = 2 :=
  dimension_two_of_twoTerm_unitary u v hne hb
    (KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 3) (by omega) _ hreturn)

/-- State the reconstruction in terms of the actual kernel return matrix
and its calculated first-jet action. The displayed common two-term formula
remains an explicit working hypothesis; the quadratic is a result. -/
-- Review role: ALTERNATIVE | BackwardReturnSelection.dimension_two_of_kernel_and_jet_return
theorem dimension_two_of_kernel_and_jet_return (compact : Bool) {m : ℕ}
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3) (R.mulVec z) (R.mulVec w) = kernel compact (m + 3) z w)
    (hresponse : ∀ x, KernelSectionTransport.pullback R (jet (m + 3) x) =
      a • jet (m + 3) x +
      b • generator (CommutatorSelection.tangentGenerator u v) (jet (m + 3) x)) :
    m + 2 = 2 := by
  have hR := matrix_of_jet_return (m + 3) (by omega) R _ a b hresponse
  rw [hR] at hreturn
  exact dimension_two_of_local_kernel_return compact u v hne hb hreturn

/-- In every larger candidate, any nontrivial return of this form has an
actual kernel-pair defect. This applies to the specified return, not to all
possible DRK operations or to the matrix exponential. -/
-- Review role: ALTERNATIVE | BackwardReturnSelection.higher_dimension_kernel_defect
theorem higher_dimension_kernel_defect (compact : Bool) (m : ℕ)
    (u v : Fin ((m + 1) + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0) :
    ∃ z w, kernel compact ((m + 1) + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) ≠
          kernel compact ((m + 1) + 3) z w := by
  apply KernelReturnRigidity.kernel_defect_of_not_unitary compact _ (by omega)
  intro hreturn
  have hd := dimension_two_of_twoTerm_unitary u v hne hb hreturn
  omega

/-- The defect can be found arbitrarily close to the chart origin; it is
not an artifact of evaluating the noncompact formula beyond its domain. -/
-- Review role: ALTERNATIVE | BackwardReturnSelection.higher_dimension_local_kernel_defect
theorem higher_dimension_local_kernel_defect (compact : Bool) (m : ℕ)
    (u v : Fin ((m + 1) + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ z w, ‖z‖ < ε ∧ ‖w‖ < ε ∧
      kernel compact ((m + 1) + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) ≠
          kernel compact ((m + 1) + 3) z w := by
  by_contra h
  push Not at h
  have hr : ∀ᶠ z in 𝓝 (0 : Fin ((m + 1) + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin ((m + 1) + 2) → ℂ),
      kernel compact ((m + 1) + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w) =
          kernel compact ((m + 1) + 3) z w := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin ((m + 1) + 2) → ℂ) hε] with z hz
    filter_upwards [Metric.ball_mem_nhds (0 : Fin ((m + 1) + 2) → ℂ) hε] with w hw
    exact h z w (by simpa using hz) (by simpa using hw)
  have hd := dimension_two_of_local_kernel_return compact u v hne hb hr
  omega

end Drk.FPL.BackwardReturnSelection
