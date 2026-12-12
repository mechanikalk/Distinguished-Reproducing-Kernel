import Concise.QuadranceSpread
import Concise.CarriedInterpretation
import Concise.ProjectionCoefficientSemantics

/-!
Projection coefficients, quadrance and spread as actual carried number points.

Every normalization uses the incidence division recipe in the actual admitted
state's frame, and its scalar quotient formula is proved. Displacement reads
out the constructed coefficient to act on the existing complex vector module.
The unique projection and its norm identities are recovered on their exact
non-null domains. No projection, quadrance, spread or covariance law is supplied
as a field of an input structure.

The signed pairing, vector-module operations and comparison proofs still use
the existing complex model. This connects geometric normalization to the
constructed arithmetic; it does not eliminate those foundational dependencies
or encode these whole geometric statements as internal TraceProof certificates.
-/

noncomputable section
namespace Concise.GeometricNormalization

open HermitianCycles CarriedInterpretation
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor

variable {compact : Bool} {Index : Type*}
variable (s : State compact Index) (hs : GluedAdmitted compact Index s)

/-- A number point constructed by the actual state's incidence division. -/
def projectionCoefficient (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) : Point s hs :=
  division s hs (ofComplex s hs (signedHermitian compact x p))
    (ofComplex s hs (signedHermitian compact p p))
    (ofComplex_ne_zero s hs _ hp)

theorem readout_projectionCoefficient (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    readout s hs (projectionCoefficient s hs x p hp) =
      signedHermitian compact x p / signedHermitian compact p p := by
  simp only [projectionCoefficient, readout_division, readout_ofComplex]

/-- The displacement coefficient is calculated by the incidence recipe. -/
def projected (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) : Homogeneous :=
  x - readout s hs (projectionCoefficient s hs x p hp) • p

def discarded (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) : Homogeneous :=
  x - projected s hs x p hp

theorem projected_eq (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    projected s hs x p hp = QuadranceSpread.projected compact x p := by
  simp only [projected, readout_projectionCoefficient, QuadranceSpread.projected]

theorem discarded_eq (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    discarded s hs x p hp = QuadranceSpread.discarded compact x p := by
  simp only [discarded, projected_eq, QuadranceSpread.discarded]

theorem projection_specification (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact (projected s hs x p hp) p = 0 ∧
      x - projected s hs x p hp =
        readout s hs (projectionCoefficient s hs x p hp) • p := by
  constructor
  · rw [projected_eq]
    exact QuadranceSpread.projection_incident compact x p hp
  · simp only [projected, sub_sub_cancel]

/-- Incidence and displacement characterize this constructed vector uniquely. -/
theorem projection_unique (x p y : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0)
    (hy : signedHermitian compact y p = 0 ∧ ∃ a : ℂ, x - y = a • p) :
    y = projected s hs x p hp := by
  obtain ⟨z, _, hz⟩ := QuadranceSpread.projection_exists_unique compact x p hp
  have spec := projection_specification s hs x p hp
  exact (hz y hy).trans
    (hz (projected s hs x p hp)
      ⟨spec.1, readout s hs (projectionCoefficient s hs x p hp), spec.2⟩).symm

/-- Normalized retained norm, as a constructed number point. -/
def quadrance (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) : Point s hs :=
  let y := projected s hs x p hd.2
  division s hs (ofComplex s hs (signedHermitian compact y y))
    (ofComplex s hs (signedHermitian compact x x))
    (ofComplex_ne_zero s hs _ hd.1)

/-- Normalized discarded norm, using the same constructed arithmetic. -/
def pointLineSpread (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) : Point s hs :=
  let y := discarded s hs x p hd.2
  division s hs (ofComplex s hs (signedHermitian compact y y))
    (ofComplex s hs (signedHermitian compact x x))
    (ofComplex_ne_zero s hs _ hd.1)

theorem readout_quadrance (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) :
    readout s hs (quadrance s hs x p hd) = QuadranceSpread.quadrance compact x p := by
  simp only [quadrance, readout_division, readout_ofComplex,
    projected_eq, QuadranceSpread.quadrance]

theorem readout_pointLineSpread (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) :
    readout s hs (pointLineSpread s hs x p hd) =
      QuadranceSpread.pointLineSpread compact x p := by
  simp only [pointLineSpread, readout_division, readout_ofComplex,
    discarded_eq, QuadranceSpread.pointLineSpread]

/-- The identity holds between constructed projective numbers themselves. -/
theorem quadrance_add_spread (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) :
    add s hs (quadrance s hs x p hd) (pointLineSpread s hs x p hd) = one s hs := by
  apply readout_injective s hs
  rw [readout_add, readout_quadrance, readout_pointLineSpread, readout_one]
  exact ProjectionCoefficientSemantics.quadrance_add_spread_of_accepted compact x p hd
    ProjectionCoefficientCore.certificate ProjectionCoefficientCore.accepted

theorem pointLineSpread_zero_iff (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) :
    pointLineSpread s hs x p hd = zero s hs ↔ signedHermitian compact x p = 0 := by
  constructor
  · intro h
    have hread := congrArg (readout s hs) h
    rw [readout_pointLineSpread, readout_zero] at hread
    exact (QuadranceSpread.pointLineSpread_zero_iff compact x p hd).mp hread
  · intro h
    apply readout_injective s hs
    rw [readout_pointLineSpread, readout_zero]
    exact (QuadranceSpread.pointLineSpread_zero_iff compact x p hd).mpr h

end Concise.GeometricNormalization
