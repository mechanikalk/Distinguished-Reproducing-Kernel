import NativeLocalSolution
import NativePolarLawSolution
import NativePositiveSolution

/-!
Run `python3 verify.py` here with the sibling concise checkout available.
The starting hypothesis is three geometric implications on a marked relation.
The comparison with complex models and the construction of a chart are separate.
-/
namespace Concise.NativeIncidenceDiagram.IncidenceToCompactDual
open LocalBook (Pressure Three InfiniteEquation unionMeaning)
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (ChartMap)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalars (imag)

variable {X : Type} {Q : X → X → Prop} {e f i : X}

/-- The geometric conditions select exactly the solutions of the repair tests
and of the extended countable equation. -/
theorem recovery :
    Pressure Q e f i ↔ Three Q e f i ∧ InfiniteEquation (unionMeaning Q e f i) :=
  ⟨fun g => ⟨g.three, LocalBook.geometric_fixed_iff.mpr g⟩,
   fun g => LocalBook.pressure_iff.mpr g.1⟩

/-- A fork occurs and no rectangle occurs. No realization is supplied. -/
theorem shape (h : Pressure Q e f i) : Plane Q :=
  ⟨h.moves.fork h.reflection, h.no_box⟩

/-- This restricts any complex realization without assuming one exists. -/
theorem dimension (h : Pressure Q e f i) {m : Nat} (l : Relabel (@orthogonal m) Q) :
    m = 2 :=
  (plane_iff m).mp (l.plane.mpr (shape h))

/-- The geometric and limit tests separately supply the marked chart. -/
theorem chart (h : Pressure Q e f i) : MarkedChart Q e f i :=
  h.point.to_ground.chart

theorem realization (h : Pressure Q e f i) : Nonempty (Relabel (@orthogonal 2) Q) := by
  obtain ⟨C, _, _, _⟩ := chart h
  exact ⟨asRelabel C⟩

theorem incidence (h : Pressure Q e f i) :
    ∃ C : ChartMap Q, C.E = e ∧ C.F = f ∧ C.axisPoint imag = i ∧
      ∀ a b c d : Scalar, Q (C.xy a b) (C.xy c d) ↔ 1 + (a * star c + b * star d) = 0 := by
  obtain ⟨C, he, hf, hi⟩ := chart h
  exact ⟨C, he, hf, hi, C.incident⟩

theorem exactDimension (h : Pressure Q e f i) (m : Nat) :
    Nonempty (Relabel (@orthogonal m) Q) ↔ m = 2 := by
  constructor
  · rintro ⟨l⟩
    exact dimension h l
  · rintro rfl
    exact realization h

/-- The first observation in the marked frame. The sign is a parameter.
The negative formula uses the native total inverse, including at zero. -/
theorem observedFormula (h : Pressure Q e f i) {s t : Bool} {k j : X → X → X}
    (obs : TransferBook.Observes Q e f s t k j) :
    ∃ C : ChartMap Q, C.E = e ∧ C.F = f ∧ C.axisPoint imag = i ∧
      ∀ a b c d : Scalar, k (C.xy a b) (C.xy c d) =
        C.axisPoint (let u := a * star c + b * star d
                     if s then (1 + u)^3 else ((1 - u)^3)⁻¹) := by
  obtain ⟨C, rfl, rfl, rfl⟩ := chart h
  obtain ⟨⟨_, _, hit, _⟩, _, _, _, _, hk, _⟩ := obs
  have full := hk.complete C hit
  have volume := (secant_readout_iff (asRelabel C) (chart_frame C) s k).mp full
  refine ⟨C, rfl, rfl, rfl, ?_⟩
  intro a b c d
  exact (signed_iff C s a b c d _).mp (volume _ _)

-- Logical strength of the recovery assumptions and the direct geometry.
#print axioms LocalBook.Pressure.twenty
#print axioms LocalBook.pressure_iff
#print axioms recovery
#print axioms LocalBook.feedback
#print axioms LocalBook.InfiniteEquation.finite_recovery
#print axioms LocalBook.InfiniteEquation.rule_recovery
#print axioms LocalBook.solution_exists
#print axioms LocalBook.solution_isomorphism
#print axioms LocalBook.independent
#print axioms LocalBook.three_iff
#print axioms shape
#print axioms LocalBook.Three.direct
#print axioms LocalBook.Three.orientations
#print axioms LocalBook.Three.compact_total
#print axioms LocalBook.Three.hyperbolic_domain

-- Realizability and dimension, followed by the separate rigidity theorem.
#print axioms dimension
#print axioms chart
#print axioms realization
#print axioms incidence
#print axioms exactDimension
#print axioms LocalBook.three_chart
#print axioms LocalBook.witness
#print axioms LocalBook.Three.rigidity

-- Oriented area, the two profiles and recovery from observations.
#print axioms NativeShear.volume_invTangent
#print axioms volume_iff
#print axioms signed_iff
#print axioms observedFormula
#print axioms LocalBook.Three.readouts
#print axioms LocalBook.solution
#print axioms LocalBook.bootstrap
end Concise.NativeIncidenceDiagram.IncidenceToCompactDual
