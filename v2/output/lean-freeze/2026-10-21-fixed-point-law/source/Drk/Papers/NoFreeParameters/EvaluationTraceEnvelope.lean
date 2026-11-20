import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The finite-family evaluation bound is calculated from the SAME evaluation
map and its adjoint. The section carrier H is not assumed finite-dimensional.
A finite orthonormal basis is supplied only for the actual value fiber V.
This is a real Hilbert-space calculation, with no selected complex phase line.

The scalar diagonal identity E E* = D I supplies the integrable trace
envelope when D is integrable. A bound on the operator norm alone would not
give this envelope for an infinite-dimensional value fiber. Neither compact
geometry nor a universal H/O kernel identification is asserted here.
-/

noncomputable section
namespace Drk.FPL.EvaluationTraceEnvelope
open MeasureTheory
open scoped BigOperators

variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {ι : Type*} [Fintype ι]

-- Review role: SUPPORT | EvaluationTraceEnvelope.diagonalTrace
def diagonalTrace (b : OrthonormalBasis ι ℝ V) (E : H →L[ℝ] V) : ℝ :=
  ∑ i, ‖E.adjoint (b i)‖ ^ 2

/-- All value coordinates contribute; this is not one selected scalar component. -/
-- Review role: MAIN | EvaluationTraceEnvelope.finite_family_bound
theorem finite_family_bound (b : OrthonormalBasis ι ℝ V) (E : H →L[ℝ] V)
    {κ : Type*} [Fintype κ] (e : κ → H) (he : Orthonormal ℝ e) :
    ∑ j, ‖E (e j)‖ ^ 2 ≤ diagonalTrace b E := by
  classical
  calc
    ∑ j, ‖E (e j)‖ ^ 2 = ∑ j, ∑ i, ‖inner ℝ (b i) (E (e j))‖ ^ 2 := by
      congr 1
      funext j
      exact (b.sum_sq_norm_inner_right (E (e j))).symm
    _ = ∑ i, ∑ j, ‖inner ℝ (e j) (E.adjoint (b i))‖ ^ 2 := by
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext j
      rw [← E.adjoint_inner_left, real_inner_comm]
    _ ≤ diagonalTrace b E := by
      apply Finset.sum_le_sum
      intro i _
      simpa using he.sum_inner_products_le (E.adjoint (b i)) (s := Finset.univ)

/-- The trace envelope is the full diagonal of the actual value-kernel product. -/
-- Review role: BRIDGE | EvaluationTraceEnvelope.diagonalTrace_eq_kernel
theorem diagonalTrace_eq_kernel (b : OrthonormalBasis ι ℝ V) (E : H →L[ℝ] V) :
    diagonalTrace b E = ∑ i, inner ℝ (b i) (E (E.adjoint (b i))) := by
  unfold diagonalTrace
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, E.adjoint_inner_left]

-- Review role: BRIDGE | EvaluationTraceEnvelope.diagonalTrace_nonneg
theorem diagonalTrace_nonneg (b : OrthonormalBasis ι ℝ V) (E : H →L[ℝ] V) :
    0 ≤ diagonalTrace b E :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A norm bound gives a trace bound only after summing the actual finite
value basis. Its dimension factor must not be discarded. -/
-- Review role: MAIN | EvaluationTraceEnvelope.diagonalTrace_le_card_mul_sq
theorem diagonalTrace_le_card_mul_sq (b : OrthonormalBasis ι ℝ V)
    (E : H →L[ℝ] V) (C : ℝ) (hE : ‖E‖ ≤ C) :
    diagonalTrace b E ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg E).trans hE
  have hi (i : ι) : ‖E.adjoint (b i)‖ ^ 2 ≤ C ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hC).2
    have hh : ‖E.adjoint (b i)‖ ≤ ‖E‖ := by
      simpa [b.orthonormal.norm_eq_one] using E.adjoint.le_opNorm (b i)
    exact hh.trans hE
  simpa [diagonalTrace] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)

/-- The coefficient is the value-fiber dimension, derived using every basis vector. -/
-- Review role: MAIN | EvaluationTraceEnvelope.diagonalTrace_of_scalar_diagonal
theorem diagonalTrace_of_scalar_diagonal (b : OrthonormalBasis ι ℝ V)
    (E : H →L[ℝ] V) (d : ℝ) (hdiag : ∀ v, E (E.adjoint v) = d • v) :
    diagonalTrace b E = (Fintype.card ι : ℝ) * d := by
  rw [diagonalTrace_eq_kernel]
  simp_rw [hdiag, inner_smul_right]
  simp [b.orthonormal.norm_eq_one]

/-- Once a source basis is available, the trace bound is an equality. -/
-- Review role: BRIDGE | EvaluationTraceEnvelope.diagonalTrace_eq_basis_energy
theorem diagonalTrace_eq_basis_energy (b : OrthonormalBasis ι ℝ V)
    {κ : Type*} [Fintype κ] (a : OrthonormalBasis κ ℝ H) (E : H →L[ℝ] V) :
    diagonalTrace b E = ∑ j, ‖E (a j)‖ ^ 2 := by
  classical
  calc
    diagonalTrace b E = ∑ i, ∑ j, ‖inner ℝ (a j) (E.adjoint (b i))‖ ^ 2 := by
      unfold diagonalTrace
      simp_rw [a.sum_sq_norm_inner_right]
    _ = ∑ j, ∑ i, ‖inner ℝ (b i) (E (a j))‖ ^ 2 := by
      rw [Finset.sum_comm]
      congr 1
      funext j
      congr 1
      funext i
      rw [real_inner_comm, E.adjoint_inner_left]
    _ = _ := by simp_rw [b.sum_sq_norm_inner_right]

-- Review role: MAIN | EvaluationTraceEnvelope.scalar_diagonal_family_bound
theorem scalar_diagonal_family_bound (b : OrthonormalBasis ι ℝ V)
    (E : H →L[ℝ] V) (d : ℝ) (hdiag : ∀ v, E (E.adjoint v) = d • v)
    {κ : Type*} [Fintype κ] (e : κ → H) (he : Orthonormal ℝ e) :
    ∑ j, ‖E (e j)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * d := by
  rw [← diagonalTrace_of_scalar_diagonal b E d hdiag]
  exact finite_family_bound b E e he

variable {X : Type*} [MeasurableSpace X]

/-- Integrability is inherited under the original sampling measure. -/
-- Review role: MAIN | EvaluationTraceEnvelope.integrable_diagonalTrace
theorem integrable_diagonalTrace (μ : Measure X) (b : OrthonormalBasis ι ℝ V)
    (E : X → H →L[ℝ] V) (D : X → ℝ) (hD : Integrable D μ)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v) :
    Integrable (fun x => diagonalTrace b (E x)) μ := by
  apply (hD.const_mul (Fintype.card ι : ℝ)).congr
  filter_upwards [hdiag] with x hx
  exact (diagonalTrace_of_scalar_diagonal b (E x) (D x) hx).symm

/-- Exact trace mass for the SAME measure and adjoint return. -/
-- Review role: MAIN | EvaluationTraceEnvelope.integrated_diagonalTrace
theorem integrated_diagonalTrace (μ : Measure X) (b : OrthonormalBasis ι ℝ V)
    (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v) :
    (∫ x, diagonalTrace b (E x) ∂μ) = (Fintype.card ι : ℝ) * ∫ x, D x ∂μ := by
  calc
    (∫ x, diagonalTrace b (E x) ∂μ) = ∫ x, (Fintype.card ι : ℝ) * D x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hdiag] with x hx
      exact diagonalTrace_of_scalar_diagonal b (E x) (D x) hx
    _ = _ := integral_const_mul _ _

/-- Exact dimension balance for the actual evaluator, with no rescaling of μ. -/
-- Review role: MAIN | EvaluationTraceEnvelope.dimension_balance_of_bases
theorem dimension_balance_of_bases (μ : Measure X) (b : OrthonormalBasis ι ℝ V)
    {κ : Type*} [Fintype κ] (a : OrthonormalBasis κ ℝ H)
    (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v) :
    (Fintype.card κ : ℝ) = (Fintype.card ι : ℝ) * ∫ x, D x ∂μ := by
  rw [← integrated_diagonalTrace μ b E D hdiag]
  simp_rw [diagonalTrace_eq_basis_energy b a]
  rw [integral_finset_sum _ (fun j _ => hint (a j))]
  simp [hparseval, a.orthonormal.norm_eq_one]

end Drk.FPL.EvaluationTraceEnvelope
