import NativeLocalSolution
import NativePolarLawSolution
import NativePositiveSolution
import NativeCheckerSolution

/-!
Run `python3 verify.py` here with the sibling concise checkout available.
The starting hypothesis is three geometric implications on a marked relation.
The comparison with complex models and the construction of a chart are separate.
-/
namespace Concise.NativeIncidenceDiagram.CayleyToCompactDual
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

-- Separate vertex types allow the same point to label a row and a column.
structure RowVertex (X : Type) where
  label : X

structure ColumnVertex (X : Type) where
  label : X

def adjacent (Q : X → X → Prop) (r : RowVertex X) (c : ColumnVertex X) : Prop :=
  Q r.label c.label

/-- The alternating walk r–c–s–d–r has four distinct vertices. -/
def FourCycle (Q : X → X → Prop) : Prop :=
  ∃ (r : RowVertex X) (c : ColumnVertex X) (s : RowVertex X) (d : ColumnVertex X),
    r ≠ s ∧ c ≠ d ∧ adjacent Q r c ∧ adjacent Q s c ∧ adjacent Q s d ∧ adjacent Q r d

theorem fourCycle_iff_box : FourCycle Q ↔ Box Q := by
  constructor
  · rintro ⟨⟨x⟩, ⟨z⟩, ⟨y⟩, ⟨w⟩, rows, cols, xz, yz, yw, xw⟩
    exact ⟨x, y, z, w, fun h => rows (congrArg RowVertex.mk h),
      fun h => cols (congrArg ColumnVertex.mk h), xz, yz, xw, yw⟩
  · rintro ⟨x, y, z, w, rows, cols, xz, yz, xw, yw⟩
    exact ⟨⟨x⟩, ⟨z⟩, ⟨y⟩, ⟨w⟩, fun h => rows (congrArg RowVertex.label h),
      fun h => cols (congrArg ColumnVertex.label h), xz, yz, yw, xw⟩

theorem noFourCycle (h : Pressure Q e f i) : ¬ FourCycle Q :=
  fun cycle => h.no_box (fourCycle_iff_box.mp cycle)

/-- In a right-cancellative table, each column contains a given value
at most once. No identity, inverses or associativity are needed. -/
theorem fixedValueNoFork {Y : Type} (M : X → X → Y) (a : Y)
    (cancel : ∀ x y z, M x z = M y z → x = y)
    (entry : ∀ x z, Q x z ↔ M x z = a) : ¬ Fork Q := by
  rintro ⟨x, y, z, ne, hx, hy⟩
  exact ne (cancel x y z (((entry x z).mp hx).trans ((entry y z).mp hy).symm))

theorem fixedValueNoPressure {Y : Type} (M : X → X → Y) (a : Y)
    (cancel : ∀ x y z, M x z = M y z → x = y)
    (entry : ∀ x z, Q x z ↔ M x z = a) : ¬ Pressure Q e f i :=
  fun h => fixedValueNoFork M a cancel entry (shape h).1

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

private theorem orientTwice (s : Bool) (a : Scalar) : oriented s (oriented s a) = a := by
  cases s
  · change - -a = a
    grind only
  · rfl

variable {s t : Bool} {k j : X → X → X}

private theorem zeroTest (C : ChartMap Q) (obs : TransferBook.Observes Q C.E C.F s t k j)
    (a b c d : Scalar) :
    Q (C.xy a b) (C.xy c d) ↔
      k (C.xy (oriented s a) (oriented s b)) (C.xy c d) = C.axisPoint 0 := by
  obtain ⟨⟨_, _, hit, _⟩, _, _, _, _, hk, _⟩ := obs
  have test := secant_pole_iff C (hk.complete C hit) (oriented s a) (oriented s b) c d
  rw [orientTwice, orientTwice, C.origin] at test
  exact test.symm

/-- For the positive observation, the zero entries are exactly the incidences. -/
theorem positiveZero (h : Pressure Q e f i) (obs : TransferBook.Observes Q e f true t k j) :
    ∃ C : ChartMap Q, C.E = e ∧ C.F = f ∧ C.axisPoint imag = i ∧
      ∀ x y, Q x y ↔ k x y = C.axisPoint 0 := by
  obtain ⟨C, rfl, rfl, rfl⟩ := chart h
  refine ⟨C, rfl, rfl, rfl, ?_⟩
  intro x y
  obtain ⟨a, b, rfl⟩ := C.exists_xy x
  obtain ⟨c, d, rfl⟩ := C.exists_xy y
  exact zeroTest C obs a b c d

/-- For the negative observation, reflect the first input. This is a test
in the full algebraic chart with the convention that the inverse of zero is zero. -/
theorem negativeZero (h : Pressure Q e f i) (obs : TransferBook.Observes Q e f false t k j) :
    ∃ C : ChartMap Q, C.E = e ∧ C.F = f ∧ C.axisPoint imag = i ∧
      ∀ a b c d : Scalar, Q (C.xy a b) (C.xy c d) ↔
        k (C.xy (-a) (-b)) (C.xy c d) = C.axisPoint 0 := by
  obtain ⟨C, rfl, rfl, rfl⟩ := chart h
  exact ⟨C, rfl, rfl, rfl, zeroTest C obs⟩

/-- For either sign a fork gives two distinct rows with the same output
in one column of the observed operation itself. -/
theorem observedCollision (h : Pressure Q e f i) (obs : TransferBook.Observes Q e f s t k j) :
    ∃ x y z, x ≠ y ∧ k x z = k y z := by
  obtain ⟨C, rfl, rfl, rfl⟩ := chart h
  obtain ⟨x, y, z, ne, hx, hy⟩ := (shape h).1
  obtain ⟨a, b, rfl⟩ := C.exists_xy x
  obtain ⟨u, v, rfl⟩ := C.exists_xy y
  obtain ⟨c, d, rfl⟩ := C.exists_xy z
  have left := (zeroTest C obs a b c d).mp hx
  have right := (zeroTest C obs u v c d).mp hy
  refine ⟨_, _, _, ?_, left.trans right.symm⟩
  intro eq
  obtain ⟨ha, hb⟩ := (C.xy_iff _ _ _ _).mp eq
  have undo (p q : Scalar) (hp : oriented s p = oriented s q) : p = q :=
    (orientTwice s p).symm.trans ((congrArg (oriented s) hp).trans (orientTwice s q))
  exact ne ((C.xy_iff _ _ _ _).mpr ⟨undo _ _ ha, undo _ _ hb⟩)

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
#print axioms fourCycle_iff_box
#print axioms noFourCycle
#print axioms fixedValueNoFork
#print axioms fixedValueNoPressure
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
#print axioms positiveZero
#print axioms negativeZero
#print axioms observedCollision
#print axioms LocalBook.Three.readouts
#print axioms LocalBook.solution
#print axioms LocalBook.bootstrap

-- The product idempotents are bits, and solving xy + z = 1 implements NAND.
#print axioms LocalBook.Three.idempotent_iff
#print axioms LocalBook.Three.gate

-- Point scripts, their semantic meaning and their recovery in the countable system.
#print axioms LocalBook.PointCheck.point_iff
#print axioms LocalBook.PointCheck.fixed_iff
#print axioms LocalBook.PointCheck.feedback
end Concise.NativeIncidenceDiagram.CayleyToCompactDual
