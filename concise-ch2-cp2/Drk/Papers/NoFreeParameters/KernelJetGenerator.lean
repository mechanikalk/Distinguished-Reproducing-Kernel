import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Differentiate the calculated kernel-section action, rather than supplying its
carrier intertwining as a hypothesis. The exponential of a skew-Hermitian
matrix is an exact kernel symmetry. Its first kernel jets form a faithful
real-linear carrier, on which the derivative is the original matrix.

The action of a line character is retained. Its derivative adds a scalar term
to raw section transport; the corresponding relative Hom action cancels it.
The quadratic selection endpoint only asks for the quadratic on these actual
first jets. It neither requires nor asserts that the whole section space has
one frequency. The geometric flow is not declared equal to the unspecified
whole-state DRK action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelJetGenerator

open KernelJetCarrier KernelSectionTransport
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

/-- The geometric matrix flow, before any dimension restriction. -/
def flow (q : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (t • q)

/-- The actual action on evaluated sections. For a skew-Hermitian generator
this is pullback by the inverse geometric flow. -/
def sectionFlow (q : Matrix n n ℂ) (t : ℝ) :
    ((n → ℂ) → ℂ) →ₗ[ℂ] ((n → ℂ) → ℂ) := pullback (flow q t)

/-- Pointwise infinitesimal section action. No bounded operator on the entire
section space is claimed; all derivative identities below are proved. -/
def generator (q : Matrix n n ℂ) (f : (n → ℂ) → ℂ) : (n → ℂ) → ℂ :=
  fun z => deriv (fun t : ℝ => sectionFlow q t f z) 0

private def matrixApply (v : n → ℂ) : Matrix n n ℂ →L[ℝ] (n → ℂ) where
  toFun q := q.mulVec v
  map_add' a b := Matrix.add_mulVec a b v
  map_smul' c q := Matrix.smul_mulVec c q v
  cont := by fun_prop

-- Review role: BRIDGE | KernelJetGenerator.flow_derivative
theorem flow_derivative (q : Matrix n n ℂ) : HasDerivAt (flow q) q 0 := by
  simpa [flow] using hasDerivAt_exp_smul_const (𝕂 := ℝ) q 0

-- Review role: BRIDGE | KernelJetGenerator.flow_unitary
theorem flow_unitary (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) (t : ℝ) :
    (flow q t).conjTranspose * flow q t = 1 := by
  have hs : t • q ∈ skewAdjoint (Matrix n n ℂ) := by
    rw [skewAdjoint.mem_iff]
    change (t • q).conjTranspose = -(t • q)
    simp [Matrix.conjTranspose_smul, hq, smul_neg]
  have hu := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs
  exact (Unitary.mem_iff.mp hu).1

/-- The same explicit kernel is maintained for the complete geometric flow. -/
-- Review role: BRIDGE | KernelJetGenerator.flow_preserves_kernel
theorem flow_preserves_kernel (compact : Bool) (p : ℕ)
    (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) (t : ℝ) (z w : n → ℂ) :
    kernel compact p ((flow q t).mulVec z) ((flow q t).mulVec w) =
      kernel compact p z w :=
  kernel_unitary_invariant compact p _ (flow_unitary q hq t) z w

omit [Fintype n] [DecidableEq n] in
private theorem pairBlock_skew (u v : n → ℂ) :
    (CommutatorSelection.pairBlock u v).conjTranspose =
      -CommutatorSelection.pairBlock u v := by
  ext i j
  simp [CommutatorSelection.pairBlock, Matrix.conjTranspose_apply, mul_comm]

/-- Skewness of the chosen geometric bracket is calculated, not requested. -/
-- Review role: SUPPORT | KernelJetGenerator.tangentGenerator_skew
theorem tangentGenerator_skew (u v : n → ℂ) :
    (CommutatorSelection.tangentGenerator u v).conjTranspose =
      -CommutatorSelection.tangentGenerator u v := by
  have ht : star (CommutatorSelection.pairBlock u v).trace =
      -(CommutatorSelection.pairBlock u v).trace := by
    rw [← Matrix.trace_conjTranspose, pairBlock_skew, Matrix.trace_neg]
  simp [CommutatorSelection.tangentGenerator, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, pairBlock_skew, ht, add_comm]

-- Review role: BRIDGE | KernelJetGenerator.commutator_flow_preserves_kernel
theorem commutator_flow_preserves_kernel (compact : Bool) (p : ℕ)
    (u v z w : n → ℂ) (t : ℝ) :
    kernel compact p ((flow (CommutatorSelection.tangentGenerator u v) t).mulVec z)
      ((flow (CommutatorSelection.tangentGenerator u v) t).mulVec w) =
      kernel compact p z w :=
  flow_preserves_kernel compact p _ (tangentGenerator_skew u v) t z w

/-- Differentiate the transport already calculated from the kernel formula.
The intertwining equation is a conclusion, not a hypothesis. -/
-- Review role: BRIDGE | KernelJetGenerator.jet_flow_derivative
theorem jet_flow_derivative (p : ℕ) (q : Matrix n n ℂ) (v z : n → ℂ) :
    HasDerivAt (fun t : ℝ => sectionFlow q t (jet p v) z)
      (jet p (q.mulVec v) z) 0 := by
  have hv := (matrixApply v).hasFDerivAt.comp_hasDerivAt 0 (flow_derivative q)
  have hj := (jetEvaluation p z).hasFDerivAt.comp_hasDerivAt 0 hv
  simpa only [sectionFlow, pullback_jet, jetEvaluation_apply] using hj

-- Review role: BRIDGE | KernelJetGenerator.generator_intertwines_jet
theorem generator_intertwines_jet (p : ℕ) (q : Matrix n n ℂ) (v : n → ℂ) :
    generator q (jet p v) = jet p (q.mulVec v) := by
  funext z
  exact (jet_flow_derivative p q v z).deriv

/-- The fiber character is exp(t alpha). It multiplies the whole section;
it is not silently set to one. -/
def weightedSectionFlow (α : ℂ) (q : Matrix n n ℂ) (t : ℝ) :
    ((n → ℂ) → ℂ) →ₗ[ℂ] ((n → ℂ) → ℂ) :=
  weightedAction (NormedSpace.exp (t • α)) (flow q t)

-- Review role: BRIDGE | KernelJetGenerator.weighted_jet_flow_derivative
theorem weighted_jet_flow_derivative (p : ℕ) (α : ℂ) (q : Matrix n n ℂ)
    (v z : n → ℂ) :
    HasDerivAt (fun t : ℝ => weightedSectionFlow α q t (jet p v) z)
      (α * jet p v z + jet p (q.mulVec v) z) 0 := by
  have hα : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • α)) α 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) α 0
  have hj := hα.mul (jet_flow_derivative p q v z)
  simpa [weightedSectionFlow, weightedAction, sectionFlow, flow, pullback] using hj

/-- The two intrinsic determinant-line characters, computed from this same
tangent flow. They are inverse, as in IntrinsicDeterminantLine.signedCharacter. -/
def determinantCharacter (compact : Bool) (q : Matrix n n ℂ) (t : ℝ) : ℂ :=
  if compact then (flow q t).det else ((flow q t).det)⁻¹

-- Review role: BRIDGE | KernelJetGenerator.determinant_character_derivative
theorem determinant_character_derivative (compact : Bool) (q : Matrix n n ℂ) :
    HasDerivAt (determinantCharacter compact q)
      (if compact then q.trace else -q.trace) 0 := by
  have hd := TraceReturn.determinant_hasDerivAt (flow q) q
    (by simp [flow]) (flow_derivative q)
  cases compact
  · have hi := (hasDerivAt_inv (x := (flow q 0).det)
        (by simp [flow])).hasFDerivAt.restrictScalars ℝ
    simpa [determinantCharacter, flow] using hi.comp_hasDerivAt 0 hd
  · exact hd

-- Review role: SUPPORT | KernelJetGenerator.determinant_character_ne_zero
theorem determinant_character_ne_zero (compact : Bool) (q : Matrix n n ℂ) (t : ℝ) :
    determinantCharacter compact q t ≠ 0 := by
  have hd : (flow q t).det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • q)))
  cases compact <;> simp [determinantCharacter, hd]

/-- Raw determinant-weighted jets retain the derived trace contribution. -/
-- Review role: BRIDGE | KernelJetGenerator.determinant_weighted_jet_derivative
theorem determinant_weighted_jet_derivative (compact : Bool) (p : ℕ)
    (q : Matrix n n ℂ) (v z : n → ℂ) :
    HasDerivAt (fun t : ℝ =>
      weightedAction (determinantCharacter compact q t) (flow q t) (jet p v) z)
      ((if compact then q.trace else -q.trace) * jet p v z +
        jet p (q.mulVec v) z) 0 := by
  have h := (determinant_character_derivative compact q).mul
    (jet_flow_derivative p q v z)
  change HasDerivAt (fun t : ℝ =>
    determinantCharacter compact q t * sectionFlow q t (jet p v) z) _ 0
  have hc0 : determinantCharacter compact q 0 = 1 := by
    cases compact <;> simp [determinantCharacter, flow]
  have hj0 : sectionFlow q 0 (jet p v) z = jet p v z := by
    simp [sectionFlow, pullback_jet, flow]
  simpa only [hc0, hj0, one_mul] using h

/-- Postcomposition and inverse line precomposition give a derived relative
carrier intertwiner even when the raw determinant character is nontrivial. -/
-- Review role: BRIDGE | KernelJetGenerator.relative_determinant_jet_derivative
theorem relative_determinant_jet_derivative (compact : Bool) (p : ℕ)
    (q : Matrix n n ℂ) (v z : n → ℂ) :
    HasDerivAt (fun t : ℝ =>
      relativeHomAction (determinantCharacter compact q t) (flow q t)
        (LinearMap.toSpanSingleton ℂ _ (jet p v)) 1 z)
      (jet p (q.mulVec v) z) 0 := by
  have he (t : ℝ) :
      relativeHomAction (determinantCharacter compact q t) (flow q t)
        (LinearMap.toSpanSingleton ℂ _ (jet p v)) 1 z =
      sectionFlow q t (jet p v) z := by
    rw [relative_jet_transport p _ (determinant_character_ne_zero compact q t)]
    simp [sectionFlow, pullback_jet]
  simpa only [he] using jet_flow_derivative p q v z

/-- A quadratic is needed only on the calculated first-response carrier.
Injectivity is supplied by the differentiated kernel, rather than postulated. -/
-- Review role: BRIDGE | KernelJetGenerator.matrix_quadratic_of_jet_quadratic
theorem matrix_quadratic_of_jet_quadratic (p : ℕ) (hp : p ≠ 0)
    (q : Matrix n n ℂ) (c : ℝ)
    (hquad : ∀ v, generator q (generator q (jet p v)) = c • jet p v) :
    q * q = (c : ℂ) • 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply jetMap_injective p hp
  change jetMap p ((q * q).mulVec v) =
    jetMap p (((c : ℂ) • (1 : Matrix n n ℂ)).mulVec v)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hc : (c : ℂ) • v = c • v := IsScalarTower.algebraMap_smul ℂ c v
  rw [hc, map_smul]
  simpa only [jetMap_apply, generator_intertwines_jet, Matrix.mulVec_mulVec] using hquad v

/-- For a single calculated tangent commutator, a nonzero quadratic on the
first kernel responses selects dimension two among candidates n >= 2. -/
-- Review role: ALTERNATIVE | KernelJetGenerator.dimension_two_of_jet_quadratic
theorem dimension_two_of_jet_quadratic {m : ℕ}
    (u v : Fin (m + 2) → ℂ) (c : ℝ) (hc : c ≠ 0)
    (hquad : ∀ x, generator (CommutatorSelection.tangentGenerator u v)
      (generator (CommutatorSelection.tangentGenerator u v) (jet (m + 3) x)) =
      c • jet (m + 3) x) : m + 2 = 2 := by
  apply QuadraticCommutatorSelection.dimension_two u v (c : ℂ)
    (by exact_mod_cast hc)
  exact matrix_quadratic_of_jet_quadratic (m + 3) (by omega) _ c hquad

-- Review role: SUPPORT | KernelJetGenerator.generator_constant
theorem generator_constant (q : Matrix n n ℂ) (a : ℂ) :
    generator q (fun _ => a) = 0 := by
  funext z
  exact (hasDerivAt_const (0 : ℝ) a).deriv

/-- The origin kernel section is a concrete witness against imposing one
nonzero scalar quadratic on the entire UNWEIGHTED geometric section action.
This is a scope check for that action, not a counterexample to the full datum. -/
-- Review role: SUPPORT | KernelJetGenerator.origin_section_not_nonzero_quadratic
theorem origin_section_not_nonzero_quadratic (compact : Bool) (p : ℕ)
    (q : Matrix n n ℂ) (c : ℝ) (hc : c ≠ 0) :
    generator q (generator q (kernelSection compact p 0)) ≠
      c • kernelSection compact p 0 := by
  have hk : kernelSection (n := n) compact p 0 = fun _ => 1 := by
    funext z
    exact kernel_origin compact p z
  rw [hk, generator_constant]
  have hz : generator q (0 : (n → ℂ) → ℂ) = 0 := generator_constant q 0
  rw [hz]
  intro h
  have he := congrFun h (0 : n → ℂ)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply hcC
  simpa [Complex.real_smul] using he.symm

end Drk.FPL.KernelJetGenerator
