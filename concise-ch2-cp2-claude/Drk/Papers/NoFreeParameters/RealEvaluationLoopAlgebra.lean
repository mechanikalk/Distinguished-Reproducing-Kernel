import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance
import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair

/-!
Recover the value-operator kernel from the SAME real evaluation/adjoint
family. A normalized cross-origin contraction makes a based product of two
local evaluation energies equal to the full two-point kernel contraction.
The value space is an arbitrary real Hilbert space: no complex scalar line,
rank-two quotient, commutativity, or value-space representation is supplied.

A common commutant of the entire energy family induces one value operator
which intertwines every evaluation and commutes with every recovered kernel
operator. Uniqueness on the section carrier uses an explicitly stated joint
faithfulness condition, and is not inferred from normalization alone.

The quaternionic degree-one calculation retains all four real value
directions and exhibits two noncommuting based loops at interior probes.
This is a calculation of that faithful evaluation model, not a full DRK
realization, field selection, or identification of an Euler generator with
a central scalar action. Such centrality is not a consequence proved here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RealEvaluationLoopAlgebra

variable {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The full value-operator kernel calculated from evaluation and its adjoint. -/
-- Review role: SUPPORT | RealEvaluationLoopAlgebra.kernel
def kernel (E : X → H →L[ℝ] V) (x y : X) : V →L[ℝ] V :=
  (E x).comp (E y).adjoint

/-- Local energy uses exactly the evaluation's real Hilbert adjoint. -/
-- Review role: SUPPORT | RealEvaluationLoopAlgebra.energy
def energy (E : X → H →L[ℝ] V) (x : X) : H →L[ℝ] H :=
  ReproductiveAdjointCovariance.gram (E x)

/-- Insert at the normalized origin, traverse two local energy operators,
then evaluate at the same origin. -/
-- Review role: SUPPORT | RealEvaluationLoopAlgebra.basedLoop
def basedLoop (E : X → H →L[ℝ] V) (o x y : X) : V →L[ℝ] V :=
  (E o).comp ((energy E x).comp ((energy E y).comp (E o).adjoint))

/-- The value action is recovered from the actual carrier operator. -/
-- Review role: SUPPORT | RealEvaluationLoopAlgebra.valueAction
def valueAction (E : X → H →L[ℝ] V) (o : X) (T : H →L[ℝ] H) : V →L[ℝ] V :=
  (E o).comp (T.comp (E o).adjoint)

section Generic

variable (E : X → H →L[ℝ] V) (o : X)
    (horigin : ∀ x, (E x).comp (E o).adjoint = 1)

include horigin

/-- Reverse cross-origin normalization follows by taking the SAME adjoints. -/
-- Review role: BRIDGE | RealEvaluationLoopAlgebra.origin_reverse
theorem origin_reverse (x : X) : (E o).comp (E x).adjoint = 1 := by
  simpa [ContinuousLinearMap.one_def] using
    congrArg ContinuousLinearMap.adjoint (horigin x)

private theorem origin_apply (x : X) (v : V) : E x ((E o).adjoint v) = v := by
  exact congrArg (fun A : V →L[ℝ] V => A v) (horigin x)

private theorem reverse_apply (x : X) (v : V) : E o ((E x).adjoint v) = v := by
  exact congrArg (fun A : V →L[ℝ] V => A v) (origin_reverse E o horigin x)

private theorem energy_origin (x : X) (v : V) :
    energy E x ((E o).adjoint v) = (E x).adjoint v := by
  change (E x).adjoint (E x ((E o).adjoint v)) = _
  rw [origin_apply E o horigin]

/-- Every two-point contraction is recovered from the local energy family.
There is no projection onto one real or complex component of the value. -/
-- Review role: MAIN | RealEvaluationLoopAlgebra.based_loop_eq_kernel
theorem based_loop_eq_kernel (x y : X) : basedLoop E o x y = kernel E x y := by
  apply ContinuousLinearMap.ext
  intro v
  change E o (energy E x (energy E y ((E o).adjoint v))) = E x ((E y).adjoint v)
  rw [energy_origin E o horigin]
  change E o ((E x).adjoint (E x ((E y).adjoint v))) = _
  rw [reverse_apply E o horigin]

variable (T : H →L[ℝ] H)
    (hcomm : ∀ x, T.comp (energy E x) = (energy E x).comp T)

include hcomm

private theorem commutant_origin (v : V) :
    T ((E o).adjoint v) = (E o).adjoint (valueAction E o T v) := by
  have h := congrArg (fun A : H →L[ℝ] H => A ((E o).adjoint v)) (hcomm o)
  change T (energy E o ((E o).adjoint v)) =
    (E o).adjoint (E o (T ((E o).adjoint v))) at h
  rw [energy_origin E o horigin] at h
  exact h

/-- A common energy commutant intertwines every adjoint insertion with one
and the same recovered value operator. -/
-- Review role: MAIN | RealEvaluationLoopAlgebra.commutant_insertion
theorem commutant_insertion (x : X) :
    T.comp (E x).adjoint = (E x).adjoint.comp (valueAction E o T) := by
  apply ContinuousLinearMap.ext
  intro v
  change T ((E x).adjoint v) = (E x).adjoint (valueAction E o T v)
  calc
    _ = T (energy E x ((E o).adjoint v)) := by rw [energy_origin E o horigin]
    _ = energy E x (T ((E o).adjoint v)) :=
      congrArg (fun A : H →L[ℝ] H => A ((E o).adjoint v)) (hcomm x)
    _ = energy E x ((E o).adjoint (valueAction E o T v)) := by
      rw [commutant_origin E o horigin T hcomm]
    _ = _ := energy_origin E o horigin _ _

/-- The same value action is forced at every evaluation; no label coverage
or inverse carrier operator is used. -/
-- Review role: MAIN | RealEvaluationLoopAlgebra.commutant_evaluation
theorem commutant_evaluation (x : X) :
    (E x).comp T = (valueAction E o T).comp (E x) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg (fun A : H →L[ℝ] H => E o (A f)) (hcomm x)
  have hi := congrArg (fun A : V →L[ℝ] H => A (E x f))
    (commutant_insertion E o horigin T hcomm x)
  change T ((E x).adjoint (E x f)) =
    (E x).adjoint (valueAction E o T (E x f)) at hi
  change E o (T ((E x).adjoint (E x f))) = E o ((E x).adjoint (E x (T f))) at h
  rw [hi, reverse_apply E o horigin, reverse_apply E o horigin] at h
  exact h.symm

/-- The recovered value action commutes with the full value-operator
kernel, not just its real part, norm, diagonal, or chosen phase component. -/
-- Review role: MAIN | RealEvaluationLoopAlgebra.commutant_kernel
theorem commutant_kernel (x y : X) :
    (valueAction E o T).comp (kernel E x y) =
      (kernel E x y).comp (valueAction E o T) := by
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun A : H →L[ℝ] V => A ((E y).adjoint v))
    (commutant_evaluation E o horigin T hcomm x)
  have hi := congrArg (fun A : V →L[ℝ] H => A v)
    (commutant_insertion E o horigin T hcomm y)
  change E x (T ((E y).adjoint v)) = valueAction E o T (E x ((E y).adjoint v)) at he
  change T ((E y).adjoint v) = (E y).adjoint (valueAction E o T v) at hi
  change valueAction E o T (E x ((E y).adjoint v)) =
    E x ((E y).adjoint (valueAction E o T v))
  rw [← he, hi]

/-- A jointly faithful evaluation family detects the entire common
commutant from its value action. The faithfulness premise is explicit. -/
-- Review role: MAIN | RealEvaluationLoopAlgebra.commutant_determined
theorem commutant_determined
    (hfaithful : ∀ f g : H, (∀ x, E x f = E x g) → f = g)
    (S : H →L[ℝ] H)
    (hS : ∀ x, S.comp (energy E x) = (energy E x).comp S)
    (hvalue : valueAction E o T = valueAction E o S) : T = S := by
  apply ContinuousLinearMap.ext
  intro f
  apply hfaithful
  intro x
  have hT := congrArg (fun A : H →L[ℝ] V => A f)
    (commutant_evaluation E o horigin T hcomm x)
  have hS' := congrArg (fun A : H →L[ℝ] V => A f)
    (commutant_evaluation E o horigin S hS x)
  change E x (T f) = valueAction E o T (E x f) at hT
  change E x (S f) = valueAction E o S (E x f) at hS'
  rw [hT, hS', hvalue]

end Generic

open Quaternion QuaternionicGeneratorContraction

private theorem quaternionic_origin (q : ℍ) :
    (QuaternionicEvaluationPair.evaluation q).comp
      (QuaternionicEvaluationPair.evaluation 0).adjoint = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  simpa using QuaternionicEvaluationPair.evaluation_contraction q 0 v

/-- In the concrete real quaternionic evaluator, based loops recover left
multiplication by the complete quaternionic kernel coefficient. -/
-- Review role: DIAGNOSTIC | RealEvaluationLoopAlgebra.quaternionic_based_loop
theorem quaternionic_based_loop (q r v : ℍ) :
    basedLoop QuaternionicEvaluationPair.evaluation 0 q r v = (1 + q * star r) * v := by
  rw [based_loop_eq_kernel _ 0 quaternionic_origin]
  exact QuaternionicEvaluationPair.evaluation_contraction q r v

/-- Two interior half-radius probe loops have a nonzero commutator. All
products are operators on the same four-dimensional real value fiber. -/
-- Review role: DIAGNOSTIC | RealEvaluationLoopAlgebra.quaternionic_loop_commutator
theorem quaternionic_loop_commutator :
    let Li := basedLoop QuaternionicEvaluationPair.evaluation 0
      ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
    let Lj := basedLoop QuaternionicEvaluationPair.evaluation 0
      ((1 / 2 : ℝ) • jUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
    Li (Lj 1) - Lj (Li 1) = (1 / 8 : ℝ) • kUnit := by
  dsimp only
  simp only [quaternionic_based_loop]
  apply Quaternion.ext <;> norm_num [iUnit, jUnit, kUnit]

/-- Full evaluation energies therefore do not automatically have a
commutative based-loop algebra or choose a complex phase quotient. -/
-- Review role: DIAGNOSTIC | RealEvaluationLoopAlgebra.quaternionic_loops_not_commuting
theorem quaternionic_loops_not_commuting :
    let Li := basedLoop QuaternionicEvaluationPair.evaluation 0
      ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
    let Lj := basedLoop QuaternionicEvaluationPair.evaluation 0
      ((1 / 2 : ℝ) • jUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
    Li.comp Lj ≠ Lj.comp Li := by
  dsimp only
  intro h
  have hz := congrArg (fun A : ℍ →L[ℝ] ℍ => A 1) h
  have hc := quaternionic_loop_commutator
  dsimp only at hc
  rw [show basedLoop QuaternionicEvaluationPair.evaluation 0
      ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
      (basedLoop QuaternionicEvaluationPair.evaluation 0
        ((1 / 2 : ℝ) • jUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ) 1) =
      basedLoop QuaternionicEvaluationPair.evaluation 0
        ((1 / 2 : ℝ) • jUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ)
      (basedLoop QuaternionicEvaluationPair.evaluation 0
        ((1 / 2 : ℝ) • iUnit) (⟨1 / 2, 0, 0, 0⟩ : ℍ) 1) from hz, sub_self] at hc
  have hk := congrArg (fun q : ℍ => q.imK) hc
  norm_num [kUnit] at hk

end Drk.FPL.RealEvaluationLoopAlgebra
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
