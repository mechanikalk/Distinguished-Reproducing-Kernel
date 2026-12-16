import NativeCompletedPhaseCoverage

/-! Coordinate scalar operators recovered from the entire family of unit
companions on the completed point carrier. Addition uses point addition,
multiplication uses composition, and inversion requires both inverse laws.
The square of the canonical companion already supplies point negation. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeCompletedCompanionScalars
open NativeCompletedPointGeometry
open NativeCauchyScalars (star)

def scalarAction (a : Scalar) (x : Point) : Point := (a*x.1,a*x.2)

theorem companion_composition (delta epsilon : Scalar) (x : Point) :
    phaseCompanion delta (phaseCompanion epsilon x) = scalarAction (-(delta*star epsilon)) x := by
  apply Prod.ext <;> simp only [phaseCompanion,scalarAction,star_mul,star_neg,star_involutive] <;> grind

theorem scalar_from_companions (delta : Scalar) (x : Point) :
    pointNeg (phaseCompanion delta (phaseCompanion 1 x)) = scalarAction delta x := by
  rw [companion_composition,star_one]
  apply Prod.ext <;> simp only [pointNeg,scalarAction] <;> grind

theorem scalarAction_zero (x : Point) : scalarAction 0 x = origin := by
  apply Prod.ext <;> simp only [scalarAction,origin] <;> grind

theorem scalarAction_one (x : Point) : scalarAction 1 x = x := by
  apply Prod.ext <;> simp only [scalarAction] <;> grind

theorem scalarAction_neg (a : Scalar) (x : Point) :
    scalarAction (-a) x = pointNeg (scalarAction a x) := by
  apply Prod.ext <;> simp only [scalarAction,pointNeg] <;> grind

theorem scalarAction_add (a b : Scalar) (x : Point) :
    scalarAction (a+b) x = pointAdd (scalarAction a x) (scalarAction b x) := by
  apply Prod.ext <;> simp only [scalarAction,pointAdd] <;> grind

theorem scalarAction_mul (a b : Scalar) (x : Point) :
    scalarAction (a*b) x = scalarAction a (scalarAction b x) := by
  apply Prod.ext <;> simp only [scalarAction] <;> grind

theorem scalarAction_faithful (a b : Scalar) (h : ∀ x, scalarAction a x = scalarAction b x) :
    a=b := by
  have h' := congrArg Prod.fst (h firstAxis)
  change a*1=b*1 at h'
  grind

theorem inverse_left (a : Scalar) (ha : a ≠ 0) (x : Point) :
    scalarAction a⁻¹ (scalarAction a x) = x := by
  rw [← scalarAction_mul,show a⁻¹*a=1 from NativeCauchyScalarInverse.inverse_mul_cancel a ha,
    scalarAction_one]

theorem inverse_right (a : Scalar) (ha : a ≠ 0) (x : Point) :
    scalarAction a (scalarAction a⁻¹ x) = x := by
  rw [← scalarAction_mul,NativeCompletedPhaseCoverage.cancel a ha,scalarAction_one]

theorem inverse_unique (a : Scalar) (ha : a ≠ 0) (g : Point → Point)
    (hg : ∀ x, scalarAction a (g x) = x) : g = scalarAction a⁻¹ := by
  funext x
  exact (inverse_left a ha (g x)).symm.trans (congrArg (scalarAction a⁻¹) (hg x))

theorem negate_from_companions (P : (Point → Point) → Prop)
    (hcomp : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hphase : ∀ delta, PhaseUnit delta → P (phaseCompanion delta))
    (f : Point → Point) (hf : P f) : P (fun x => pointNeg (f x)) := by
  have h := hphase 1 one_phase_unit
  have h' := hcomp _ _ h (hcomp _ _ h hf)
  simpa only [phaseCompanion_square 1 one_phase_unit] using h'

theorem unit_scalar_operator (P : (Point → Point) → Prop)
    (hcomp : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hphase : ∀ delta, PhaseUnit delta → P (phaseCompanion delta))
    (delta : Scalar) (hd : PhaseUnit delta) : P (scalarAction delta) := by
  have h := negate_from_companions P hcomp hphase _
    (hcomp _ _ (hphase delta hd) (hphase 1 one_phase_unit))
  simpa only [scalar_from_companions] using h

theorem full_scalar_recovery (P : (Point → Point) → Prop)
    (hadd : ∀ f g, P f → P g → P (fun x => pointAdd (f x) (g x)))
    (hcomp : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hinv : ∀ f g, P f → (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → P g)
    (hphase : ∀ delta, PhaseUnit delta → P (phaseCompanion delta))
    (a : Scalar) : P (scalarAction a) := by
  apply NativeCompletedPhaseCoverage.unit_phase_generates_scalar
    (fun a => P (scalarAction a)) ?_ ?_ ?_ ?_ ?_ a
  · intro a ha
    rw [show scalarAction (-a) = (fun x => pointNeg (scalarAction a x)) from funext (scalarAction_neg a)]
    exact negate_from_companions P hcomp hphase _ ha
  · intro a b ha hb
    rw [show scalarAction (a+b) = (fun x => pointAdd (scalarAction a x) (scalarAction b x)) from
      funext (scalarAction_add a b)]
    exact hadd _ _ ha hb
  · intro a b ha hb
    rw [show scalarAction (a*b) = (fun x => scalarAction a (scalarAction b x)) from
      funext (scalarAction_mul a b)]
    exact hcomp _ _ ha hb
  · intro a ha hz
    exact hinv _ _ ha (inverse_right a hz) (inverse_left a hz)
  · exact unit_scalar_operator P hcomp hphase

/-- No scalar operator, zero, negation or inverse is a primitive generator. -/
inductive Generated : (Point → Point) → Prop where
  | phase (delta : Scalar) (h : PhaseUnit delta) : Generated (phaseCompanion delta)
  | add (f g : Point → Point) : Generated f → Generated g → Generated (fun x => pointAdd (f x) (g x))
  | compose (f g : Point → Point) : Generated f → Generated g → Generated (fun x => f (g x))
  | inverse (f g : Point → Point) : Generated f →
      (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → Generated g

theorem every_scalar_generated (a : Scalar) : Generated (scalarAction a) :=
  full_scalar_recovery Generated Generated.add Generated.compose Generated.inverse Generated.phase a

end Concise.NativeCompletedCompanionScalars
