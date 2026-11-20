import Drk.Papers.NoFreeParameters.ContrapositiveSelection
import Drk.Papers.NoFreeParameters.ConjunctiveReturn
import Drk.Papers.NoFreeParameters.TraceReturn

/-!
Suppliers for the alternative selection route, reusing the established scalar
conclusions for the SAME generator. No original proof is modified.

The evaluated Gram formula is redundant once those conclusions and an actual
transition have been established. A nontrivial mixed return is also available
from the proved quadratic, without an additional chosen event or `b ≠ 0`.
These facts do not identify a candidate's coordinate representation or prove
its horizontal covariance / complex determinant preservation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ReturnSupplierBridge

open Drk.DRK Drk.DRK.ReturnInvariant

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal
local instance (Q : H →L[ℂ] H) : NormedRing (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.normedRing _
local instance (Q : H →L[ℂ] H) : NormedAlgebra ℝ (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.toNormedAlgebra _
local instance (Q : H →L[ℂ] H) : IsTopologicalRing (Algebra.adjoin ℝ {Q}) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- Exact Gram return is already a conclusion of the established joint
return theorem, not another input to selection. -/
-- Review role: BRIDGE | ReturnSupplierBridge.exact_return_of_scalar_conclusions
theorem exact_return_of_scalar_conclusions
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    KernelTransport.ReturnsKernel (twoTerm Q a b) :=
  (returns_iff_defect_zero _).mpr
    (ConjunctiveReturn.no_kernel_defect_of_scalar_conclusions h)

/-- The former `hgram` input follows from the existing scalar conclusions
and actual transition. This identifies evaluated kernels; it does not assert
that an arbitrary state's successor equals its RKHS transport. -/
-- Review role: BRIDGE | ReturnSupplierBridge.returned_gram_of_scalar_conclusions
theorem returned_gram_of_scalar_conclusions
    {Kernel State : Type*} [Zero Kernel]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (R : KernelRealization P H X)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    {state next : State} {k : Kernel}
    (hout : P.action state = some (k, next))
    (htransition : D.Transition state next) (z w : X) :
    R.evaluate k z w =
      inner ℂ (twoTerm Q a b (R.sectionAt z))
        (twoTerm Q a b (R.sectionAt w)) := by
  rw [R.returned_value hout D htransition, R.value_eq]
  exact (exact_return_of_scalar_conclusions h z w).symm

/-- The proved quadratic supplies an exact mixed return of the SAME Q at
coefficient `1 / ω`, and proves that coefficient nonzero. This changes neither
K nor its normalization, and requests no extra mixed-return hypothesis. -/
-- Review role: BRIDGE | ReturnSupplierBridge.quarter_return_of_scalar_conclusions
theorem quarter_return_of_scalar_conclusions
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    ∃ ω : ℝ, 0 < ω ∧
      Q * Q = (-(ω ^ 2 : ℝ) : ℂ) • 1 ∧
      ω⁻¹ ≠ 0 ∧ KernelTransport.ReturnsKernel (twoTerm Q 0 ω⁻¹) := by
  obtain ⟨hQ, _, ω, hω, hquad, _⟩ := h
  refine ⟨ω, hω, hquad, inv_ne_zero hω.ne', ?_⟩
  rw [returns_iff_gram, gram_of_quadratic Q hQ hquad]
  have he : (0 : ℝ) ^ 2 + ω ^ 2 * (ω⁻¹) ^ 2 = 1 := by
    field_simp
    norm_num
  rw [he]
  simp

/-- Exponentiating Q inside its generated algebra gives exactly its existing
ambient exponential. Thus the represented flow does not introduce a second
operator evolution. The inclusion compatibility is proved, not supplied. -/
-- Review role: BRIDGE | ReturnSupplierBridge.generated_flow_eq
theorem generated_flow_eq
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (t : ℝ) :
    let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
    ((NormedSpace.exp (t • q) : Algebra.adjoin ℝ {Q}) : H →L[ℂ] H) =
      NormedSpace.exp (t • Q) := by
  dsimp only
  obtain ⟨_, _, ω, hω, hquad, _⟩ := h
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hraw : Q * Q = (-(ω ^ 2)) • (1 : H →L[ℂ] H) := by
    change Q * Q = Complex.ofReal (-(ω ^ 2)) • 1
    simpa only [Complex.ofReal_neg] using hquad
  have hsub : q * q = (-(ω ^ 2)) • 1 := by
    exact Subtype.ext hraw
  change ((NormedSpace.exp (t • q) : Algebra.adjoin ℝ {Q}) : H →L[ℂ] H) = _
  rw [ConjunctiveReturn.exponential_formula q hω hsub,
    ConjunctiveReturn.exponential_formula Q hω hraw]
  rfl

end Drk.FPL.ReturnSupplierBridge
