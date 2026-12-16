import Concise.GeometricNormalization

/-!
Actual-event transport of carried projective numbers and their assignments.
The representative data is the actual homogeneous event applied to the input
vector. The inverse-frame coordinates are proved unchanged from covariance of
the carried basis. This proves quotient well-definedness and covariance of the
literal incidence operations, not a backwards definition from scalar readout.

Factor assignments are moved by that same point map before evaluation. For
normalization, both geometric vectors are also moved by the actual event and
all non-null hypotheses are transported by its proved signed isometry.
Projection is a vector and may be zero. Complex/module/quotient foundations,
phased vector-lift calibration, and full-projective domains remain unchanged.
-/

noncomputable section
namespace Concise.CarriedTransport

open ProjectiveArithmetic (H)
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open scoped BigOperators

variable {compact : Bool} {Index : Type*}
variable (s : State compact Index) (hs : GluedAdmitted compact Index s)

/-- Same coordinates in the old and successor carried frames, from the actual
same-label covariance of their three vectors. -/
theorem event_frameEquiv (x : H) :
    LogicTransport.eventLinear s (CarriedArithmetic.stateEquiv s hs x) =
      CarriedArithmetic.stateEquiv (LogicTransport.next s) (LogicTransport.next_admitted hs) x := by
  have hexp : x = ∑ i : Fin 3, x i • CompatibleLogic.axis i := by
    ext j
    fin_cases j <;> simp [CompatibleLogic.axis, Fin.sum_univ_succ]
  have haxes (i : Fin 3) :
      LogicTransport.eventLinear s (CarriedArithmetic.stateEquiv s hs (CompatibleLogic.axis i)) =
        CarriedArithmetic.stateEquiv (LogicTransport.next s) (LogicTransport.next_admitted hs)
          (CompatibleLogic.axis i) :=
    LogicTransport.event_frame_vector s hs i
  calc
    _ = LogicTransport.eventLinear s
        (CarriedArithmetic.stateEquiv s hs (∑ i : Fin 3, x i • CompatibleLogic.axis i)) :=
      congrArg (fun y => LogicTransport.eventLinear s (CarriedArithmetic.stateEquiv s hs y)) hexp
    _ = CarriedArithmetic.stateEquiv (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (∑ i : Fin 3, x i • CompatibleLogic.axis i) := by
      simp only [map_sum, map_smul, haxes]
    _ = _ := congrArg (CarriedArithmetic.stateEquiv (LogicTransport.next s)
      (LogicTransport.next_admitted hs)) hexp.symm

theorem event_pullback (p : H) :
    (CarriedArithmetic.stateEquiv (LogicTransport.next s) (LogicTransport.next_admitted hs)).symm
      (LogicTransport.eventLinear s p) = (CarriedArithmetic.stateEquiv s hs).symm p := by
  have h := event_frameEquiv s hs ((CarriedArithmetic.stateEquiv s hs).symm p)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, LinearEquiv.symm_apply_apply]

/-- The value is literally the actual homogeneous event, with finiteness
proved in the successor's carried coordinates. -/
def moveRepresentative (p : CarriedInterpretation.Representative s hs) :
    CarriedInterpretation.Representative (LogicTransport.next s) (LogicTransport.next_admitted hs) :=
  ⟨LogicTransport.eventLinear s p.val, by
    simpa only [event_pullback s hs] using p.property⟩

theorem moveRepresentative_toNumber (p : CarriedInterpretation.Representative s hs) :
    CarriedInterpretation.toNumber (LogicTransport.next s) (LogicTransport.next_admitted hs)
      (moveRepresentative s hs p) = CarriedInterpretation.toNumber s hs p := by
  apply Subtype.ext
  exact event_pullback s hs p.val

/-- Quotient lift of the literal event action, with actual rescaling respected. -/
def move : CarriedInterpretation.Point s hs →
    CarriedInterpretation.Point (LogicTransport.next s) (LogicTransport.next_admitted hs) :=
  Quotient.map (moveRepresentative s hs)
    (fun _ _ h => CarriedInterpretation.equivalent_map (LogicTransport.eventEquiv s hs) h)

theorem move_classOf (p : CarriedInterpretation.Representative s hs) :
    move s hs (CarriedInterpretation.classOf s hs p) =
      CarriedInterpretation.classOf (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (moveRepresentative s hs p) := rfl

theorem toStandard_move (p : CarriedInterpretation.Point s hs) :
    CarriedInterpretation.toStandard (LogicTransport.next s) (LogicTransport.next_admitted hs)
      (move s hs p) = CarriedInterpretation.toStandard s hs p := by
  refine Quotient.inductionOn p ?_
  intro p
  change ProjectiveInterpretation.classOf
    (CarriedInterpretation.toNumber (LogicTransport.next s) (LogicTransport.next_admitted hs)
      (moveRepresentative s hs p)) = _
  rw [moveRepresentative_toNumber]
  rfl

theorem readout_move (p : CarriedInterpretation.Point s hs) :
    CarriedInterpretation.readout (LogicTransport.next s) (LogicTransport.next_admitted hs)
      (move s hs p) = CarriedInterpretation.readout s hs p := by
  simp only [CarriedInterpretation.readout, toStandard_move]

theorem move_injective : Function.Injective (move s hs) := by
  intro p q h
  apply CarriedInterpretation.toStandard_injective s hs
  have he := congrArg (CarriedInterpretation.toStandard (LogicTransport.next s)
    (LogicTransport.next_admitted hs)) h
  simpa only [toStandard_move] using he

theorem move_zero : move s hs (CarriedInterpretation.zero s hs) =
    CarriedInterpretation.zero (LogicTransport.next s) (LogicTransport.next_admitted hs) := by
  apply CarriedInterpretation.toStandard_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [toStandard_move, CarriedInterpretation.toStandard_zero, CarriedInterpretation.toStandard_zero]

theorem move_one : move s hs (CarriedInterpretation.one s hs) =
    CarriedInterpretation.one (LogicTransport.next s) (LogicTransport.next_admitted hs) := by
  apply CarriedInterpretation.toStandard_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [toStandard_move, CarriedInterpretation.toStandard_one, CarriedInterpretation.toStandard_one]

theorem move_ofComplex (a : ℂ) : move s hs (CarriedInterpretation.ofComplex s hs a) =
    CarriedInterpretation.ofComplex (LogicTransport.next s) (LogicTransport.next_admitted hs) a := by
  apply CarriedInterpretation.readout_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [readout_move, CarriedInterpretation.readout_ofComplex, CarriedInterpretation.readout_ofComplex]

theorem move_add (p q : CarriedInterpretation.Point s hs) :
    move s hs (CarriedInterpretation.add s hs p q) =
      CarriedInterpretation.add (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (move s hs p) (move s hs q) := by
  apply CarriedInterpretation.toStandard_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  simp only [toStandard_move, CarriedInterpretation.toStandard_add]

theorem move_mul (p q : CarriedInterpretation.Point s hs) :
    move s hs (CarriedInterpretation.mul s hs p q) =
      CarriedInterpretation.mul (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (move s hs p) (move s hs q) := by
  apply CarriedInterpretation.toStandard_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  simp only [toStandard_move, CarriedInterpretation.toStandard_mul]

theorem move_ne_zero (p : CarriedInterpretation.Point s hs)
    (hp : p ≠ CarriedInterpretation.zero s hs) :
    move s hs p ≠ CarriedInterpretation.zero (LogicTransport.next s) (LogicTransport.next_admitted hs) := by
  rw [← move_zero s hs]
  exact fun h => hp (move_injective s hs h)

theorem move_division (p q : CarriedInterpretation.Point s hs)
    (hq : q ≠ CarriedInterpretation.zero s hs) :
    move s hs (CarriedInterpretation.division s hs p q hq) =
      CarriedInterpretation.division (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (move s hs p) (move s hs q) (move_ne_zero s hs q hq) := by
  apply CarriedInterpretation.toStandard_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  simp only [toStandard_move, CarriedInterpretation.toStandard_division]

/-- The factor assignment itself is physically moved by the actual event. -/
def moveValues (values : Nat → CarriedInterpretation.Point s hs) :
    Nat → CarriedInterpretation.Point (LogicTransport.next s) (LogicTransport.next_admitted hs) :=
  fun n => move s hs (values n)

theorem move_evaluate (values : Nat → CarriedInterpretation.Point s hs)
    (word : ProductCertificateCore.Word) :
    move s hs (ProductCertificateCore.evaluate (CarriedInterpretation.interpretation s hs) values word) =
      ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next s) (LogicTransport.next_admitted hs))
        (moveValues s hs values) word := by
  induction word with
  | nil => exact move_one s hs
  | cons n word ih =>
      change move s hs (CarriedInterpretation.mul s hs (values n)
        (ProductCertificateCore.evaluate (CarriedInterpretation.interpretation s hs) values word)) = _
      rw [move_mul, ih]
      rfl

theorem transported_product_of_formula (values : Nat → CarriedInterpretation.Point s hs)
    (p q : ProductCertificateCore.Word)
    (h : CubicCheckerCore.Holds (ProductCertificateCore.formulaFor p q)) :
    ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next s) (LogicTransport.next_admitted hs))
        (moveValues s hs values) p =
      ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next s) (LogicTransport.next_admitted hs))
        (moveValues s hs values) q := by
  rw [← move_evaluate, ← move_evaluate]
  exact congrArg (move s hs) (CarriedInterpretation.product_of_formula s hs values p q h)

theorem transported_certified_product (values : Nat → CarriedInterpretation.Point s hs)
    (p q : ProductCertificateCore.Word) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ProductCertificateCore.formulaFor p q) = true) :
    ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next s) (LogicTransport.next_admitted hs))
        (moveValues s hs values) p =
      ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next s) (LogicTransport.next_admitted hs))
        (moveValues s hs values) q := by
  rw [← move_evaluate, ← move_evaluate]
  exact congrArg (move s hs) (CarriedInterpretation.certified_product s hs values p q certificate h)

include hs in
/-- Exact signed isometry of the actual homogeneous event. -/
theorem event_pairing (x y : H) :
    HermitianCycles.signedHermitian compact (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s y) =
      HermitianCycles.signedHermitian compact x y := by
  have h := LogicTransport.event_preserves_actual_pairing s hs x y
  simpa only [CarriedArithmetic.signedPairing_eq] using h

include hs in
theorem event_nonnull (p : H) (hp : HermitianCycles.signedHermitian compact p p ≠ 0) :
    HermitianCycles.signedHermitian compact (LogicTransport.eventLinear s p)
      (LogicTransport.eventLinear s p) ≠ 0 := by
  rwa [event_pairing s hs]

include hs in
theorem event_pairDomain (x p : H) (hd : QuadranceSpread.PairDomain compact x p) :
    QuadranceSpread.PairDomain compact (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) :=
  ⟨event_nonnull s hs x hd.1, event_nonnull s hs p hd.2⟩

theorem move_projectionCoefficient (x p : H) (hp : HermitianCycles.signedHermitian compact p p ≠ 0) :
    move s hs (GeometricNormalization.projectionCoefficient s hs x p hp) =
      GeometricNormalization.projectionCoefficient (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) (event_nonnull s hs p hp) := by
  apply CarriedInterpretation.readout_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [readout_move, GeometricNormalization.readout_projectionCoefficient,
    GeometricNormalization.readout_projectionCoefficient, event_pairing s hs, event_pairing s hs]

theorem event_projected (x p : H) (hp : HermitianCycles.signedHermitian compact p p ≠ 0) :
    LogicTransport.eventLinear s (GeometricNormalization.projected s hs x p hp) =
      GeometricNormalization.projected (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) (event_nonnull s hs p hp) := by
  simp only [GeometricNormalization.projected, map_sub, map_smul,
    GeometricNormalization.readout_projectionCoefficient, event_pairing s hs]

theorem event_discarded (x p : H) (hp : HermitianCycles.signedHermitian compact p p ≠ 0) :
    LogicTransport.eventLinear s (GeometricNormalization.discarded s hs x p hp) =
      GeometricNormalization.discarded (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) (event_nonnull s hs p hp) := by
  simp only [GeometricNormalization.discarded, map_sub, event_projected]

theorem move_quadrance (x p : H) (hd : QuadranceSpread.PairDomain compact x p) :
    move s hs (GeometricNormalization.quadrance s hs x p hd) =
      GeometricNormalization.quadrance (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) (event_pairDomain s hs x p hd) := by
  apply CarriedInterpretation.readout_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [readout_move]
  simp only [GeometricNormalization.quadrance, CarriedInterpretation.readout_division,
    CarriedInterpretation.readout_ofComplex]
  rw [← event_projected, event_pairing s hs, event_pairing s hs]

theorem move_spread (x p : H) (hd : QuadranceSpread.PairDomain compact x p) :
    move s hs (GeometricNormalization.pointLineSpread s hs x p hd) =
      GeometricNormalization.pointLineSpread (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s x) (LogicTransport.eventLinear s p) (event_pairDomain s hs x p hd) := by
  apply CarriedInterpretation.readout_injective (LogicTransport.next s) (LogicTransport.next_admitted hs)
  rw [readout_move]
  simp only [GeometricNormalization.pointLineSpread, CarriedInterpretation.readout_division,
    CarriedInterpretation.readout_ofComplex]
  rw [← event_discarded, event_pairing s hs, event_pairing s hs]

end Concise.CarriedTransport
