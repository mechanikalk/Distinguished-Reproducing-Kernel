import Concise.Geometry
import Drk.Papers.NoFreeParameters.RealHomogeneousPowerReturn
import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn

/-!
# The manuscript's specified four-family comparison

FPL 178–297 fixes the kernel profiles and their evaluated return rules. The
noncomplex exclusions below retain every positive measure, sampling map,
whole-state type, carried kernel field and successor within those rules.
Integrability and exact reproduction follow from admission's predecessor;
they are not added as independent assumptions. The complex unit anchor and
same-generator trace condition remain explicit family conditions.

The noncompact chart is the actual open unit ball. Local return on pairs for
which both original and transformed points are in the chart suffices for
dimension selection. Global totalized inversion at a pole is not an analytic
premise. These are source-facing Lean proofs; internal arithmetic encoding
and removal of the analytic Mathlib dependency remain separate obligations.
-/

noncomputable section
namespace Concise.FourFamilySelection

open Drk Drk.FPL Drk.DRK MeasureTheory Filter Topology
open KernelJetCarrier CommutatorSelection
open scoped BigOperators

/-- The literal common positive-measure return condition. Integrability is
part of the source's defined integral, not totalized integration at failure. -/
def Reproduces {X Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : X → X → V) (combine : V → V → V) (μ : Measure Ω) (label : Ω → X) : Prop :=
  ∀ x y, Integrable (fun a => combine (K x (label a)) (K (label a) y)) μ ∧
    (∫ a, combine (K x (label a)) (K (label a) y) ∂μ) = K x y

theorem real_no_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (μ : Measure Ω) (label : Ω → Fin (n + 1) → ℝ) :
    ¬ Reproduces (RealHomogeneousPowerObstruction.ambientKernel (n + 1))
      (fun a b => a * b) μ label := by
  intro h
  let j : Fin (n + 1) := ⟨1, by omega⟩
  exact RealHomogeneousPowerObstruction.no_ambient_reproducing_measure
    (n + 1) (by omega) μ label 0 j (by simp [j])
    (fun x y => (h x y).1) (fun x y => (h x y).2)

theorem quaternionic_no_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (hd : 2 ≤ d) (μ : Measure Ω) (label : Ω → Fin d → Quaternion ℝ) :
    ¬ Reproduces QuaternionicCompactFrameRestriction.ambientKernel
      (fun a b => a * b) μ label := by
  intro h
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  apply QuaternionicCompactFrameRestriction.no_ambient_reproduction μ label i j (by simp [i, j])
  · intro a b
    exact (h _ _).1
  · intro a b
    exact (h _ _).2

theorem octonionic_no_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → OctonionicBoundaryObstruction.Horizontal) :
    ¬ Reproduces OctonionicWeightedCubicMeasure.kernel
      OctonionicBoundaryObstruction.octMul μ label := by
  intro h
  exact OctonionicWeightedCubicMeasure.no_positive_reproducing_measure μ label
    (fun a b => (h _ _).1) (fun a b => (h _ _).2)

/-- The manuscript's compact affine chart or noncompact unit ball. -/
def ChartDomain (compact : Bool) {m : ℕ} (z : Fin m → ℂ) : Prop :=
  compact = true ∨ ∑ i, Complex.normSq (z i) < 1

theorem chart_near_zero (compact : Bool) (m : ℕ) :
    ∀ᶠ z : Fin m → ℂ in 𝓝 0, ChartDomain compact z := by
  have hc : Continuous (fun z : Fin m → ℂ => ∑ i, Complex.normSq (z i)) :=
    continuous_finset_sum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i))
  have ht : Tendsto (fun z : Fin m → ℂ => ∑ i, Complex.normSq (z i)) (𝓝 0) (𝓝 0) := by
    simpa using hc.continuousAt.tendsto (x := (0 : Fin m → ℂ))
  exact (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono fun _ h => Or.inr h

theorem transformed_chart_near_zero (compact : Bool) (m : ℕ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    ∀ᶠ z : Fin m → ℂ in 𝓝 0, ChartDomain compact (R.mulVec z) := by
  have hc : Continuous (fun z : Fin m → ℂ => R.mulVec z) := by
    fun_prop
  have ht : Tendsto (fun z : Fin m → ℂ => R.mulVec z) (𝓝 0) (𝓝 0) := by
    simpa using hc.continuousAt.tendsto (x := (0 : Fin m → ℂ))
  exact ht.eventually (chart_near_zero compact m)

/-- Return is only required where the original and transformed chart points
are valid. In particular this does not assert a value at an inverse-kernel pole. -/
def ChartReturn (compact : Bool) (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ z w, ChartDomain compact z → ChartDomain compact w →
    ChartDomain compact (R.mulVec z) → ChartDomain compact (R.mulVec w) →
    kernel compact (m + 1) (R.mulVec z) (R.mulVec w) = kernel compact (m + 1) z w

theorem unitary_of_chart_return (compact : Bool) (m : ℕ)
    (R : Matrix (Fin m) (Fin m) ℂ) (h : ChartReturn compact m R) :
    R.conjTranspose * R = 1 := by
  apply KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 1) (by omega) R
  filter_upwards [chart_near_zero compact m, transformed_chart_near_zero compact m R]
    with z hz hRz
  filter_upwards [chart_near_zero compact m, transformed_chart_near_zero compact m R]
    with w hw hRw
  exact h z w hz hw hRz hRw

theorem chart_return_iff_global_return (compact : Bool) (m : ℕ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    ChartReturn compact m R ↔
      ∀ z w, kernel compact (m + 1) (R.mulVec z) (R.mulVec w) =
        kernel compact (m + 1) z w := by
  constructor
  · intro h
    exact (KernelReturnRigidity.kernel_return_iff_unitary compact (m + 1) (by omega) R).2
      (unitary_of_chart_return compact m R h)
  · intro h z w _ _ _ _
    exact h z w

/-- The dimension necessity uses only valid chart evaluations and the two
explicit carried-frame conditions from FPL 239–253. -/
theorem dimension_two_of_chart_return (compact : Bool) (m : ℕ)
    (u v : Fin m → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0)
    (hreturn : ChartReturn compact m (tangentGenerator u v)) : m = 2 := by
  have hU := unitary_of_chart_return compact m (tangentGenerator u v) hreturn
  rw [KernelJetGenerator.tangentGenerator_skew, neg_mul] at hU
  have hquad : tangentGenerator u v * tangentGenerator u v = (-1 : ℂ) • 1 := by
    rw [neg_smul, one_smul]
    exact neg_eq_iff_eq_neg.mp hU
  exact QuadraticCommutatorSelection.dimension_eq_two_of_trace_zero
    (QuadraticCommutatorSelection.dimension_pos_of_unit_anchor u hu)
    u v (-1) (by norm_num) hquad htrace

section RealFamily
variable {Ω State : Type*} [MeasurableSpace Ω]

/-- Exactly degree n+1 on n+1 homogeneous real coordinates, for all n≥1. -/
theorem real_admitted_empty (n : ℕ) (hn : 1 ≤ n)
    (μ : Measure Ω) (label : Ω → Fin (n + 1) → ℝ)
    (kernelIn : State → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (RealHomogeneousPowerReturn.proposal (n + 1) (0 : Fin (n + 1))
      μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  RealHomogeneousPowerReturn.dimension_degree_admitted_empty n hn μ label kernelIn extra next D

end RealFamily

section QuaternionicFamily
variable {Ω State : Type*} [MeasurableSpace Ω]

/-- The required nonempty coordinate carrier is constructed from d≥2. -/
def quaternionicProposal (d : ℕ) (hd : 2 ≤ d)
    (μ : Measure Ω) (label : Ω → Fin d → Quaternion ℝ)
    (kernelIn : State → (Fin d → Quaternion ℝ) → (Fin d → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State) :
    ClosureProposal ((Fin d → Quaternion ℝ) → (Fin d → Quaternion ℝ) → Quaternion ℝ) State := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact QuaternionicCandidateRuleExclusion.homogeneousProposal μ label kernelIn extra next

theorem quaternionic_admitted_empty (d : ℕ) (hd : 2 ≤ d)
    (μ : Measure Ω) (label : Ω → Fin d → Quaternion ℝ)
    (kernelIn : State → (Fin d → Quaternion ℝ) → (Fin d → Quaternion ℝ) → Quaternion ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (quaternionicProposal d hd μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  intro s hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact QuaternionicCandidateRuleExclusion.no_transition μ label kernelIn extra next
    (by simpa using hd) D p s ⟨hp, hout, hs⟩

end QuaternionicFamily

section OctonionicFamily
variable {Ω State : Type*} [MeasurableSpace Ω]

/-- The full eight-real-coordinate affine norm-cubic, with arbitrary samples. -/
theorem octonionic_admitted_empty
    (μ : Measure Ω) (label : Ω → OctonionicBoundaryObstruction.Horizontal)
    (kernelIn : State → OctonionicBoundaryObstruction.Horizontal →
      OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (OctonionicConvolutionReturn.compactProposal
      μ label kernelIn extra next).AdmittedDomain) :
    ∀ s, ¬ D.admitted s :=
  OctonionicConvolutionReturn.compact_admitted_empty μ label kernelIn extra next D

end OctonionicFamily

/-- Exact nonempty-admission equivalence for every natural complex dimension
and both signs, using the source's unit anchor and same-generator trace. -/
theorem complex_admission_iff (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : GlobalReturnSelection.Coordinate m)
      (kernelIn : State → GlobalReturnSelection.Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧ (tangentGenerator u v).trace = 0 ∧
        ∃ s, D.admitted s) ↔ m = 2 :=
  ConstructedSelection.unit_trace_admission_iff_dimension_two compact m

end Concise.FourFamilySelection
