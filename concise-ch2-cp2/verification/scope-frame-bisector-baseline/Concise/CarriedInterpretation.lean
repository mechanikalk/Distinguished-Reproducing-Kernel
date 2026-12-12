import Concise.CarriedArithmetic
import Concise.ProjectiveInterpretation
import Concise.ProjectiveReciprocal

/-!
Certificate semantics on the actual admitted state's finite projective line.

Representatives are actual homogeneous vectors, finite in the carried frame;
the quotient relation is nonzero homogeneous scaling. Addition and product
evaluate the literal state-frame incidence recipes. Their comparison with the
standard projective interpretation is a theorem, not the definition of either
operation. The zero and unit representatives also evaluate the frame O and I.

The calibration is the actual state's carried vector lifts and their specified
vector sum. Its preexisting complex/module foundation and Quotient.sound remain
explicit. This constructs no admitted state and does not derive calibration
from three unphased projective rays. The noncompact model uses the full
projective extension; finite arithmetic is not claimed closed in the CH2 ball.
-/

noncomputable section
namespace Concise.CarriedInterpretation

open ProjectiveArithmetic (H Equivalent)
open ProjectiveArithmetic.Construction
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor

variable {compact : Bool} {Index : Type*}

theorem equivalent_map (E : H ≃ₗ[ℂ] H) {p q : H} (h : Equivalent p q) :
    Equivalent (E p) (E q) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, E.map_smul c p⟩

variable (s : State compact Index) (hs : GluedAdmitted compact Index s)

/-- Actual finite homogeneous representatives in the carried number line. -/
def Representative := {p : H //
  (CarriedArithmetic.stateEquiv s hs).symm p 0 ≠ 0 ∧
    (CarriedArithmetic.stateEquiv s hs).symm p 2 = 0}

def toNumber (p : Representative s hs) : ProjectiveArithmetic.Number :=
  ⟨(CarriedArithmetic.stateEquiv s hs).symm p.val, p.property⟩

def fromNumber (p : ProjectiveArithmetic.Number) : Representative s hs :=
  ⟨CarriedArithmetic.stateEquiv s hs p.val, by
    simpa only [LinearEquiv.symm_apply_apply] using p.property⟩

theorem toNumber_fromNumber (p : ProjectiveArithmetic.Number) :
    toNumber s hs (fromNumber s hs p) = p := by
  apply Subtype.ext
  exact (CarriedArithmetic.stateEquiv s hs).symm_apply_apply p.val

theorem fromNumber_toNumber (p : Representative s hs) :
    fromNumber s hs (toNumber s hs p) = p := by
  apply Subtype.ext
  exact (CarriedArithmetic.stateEquiv s hs).apply_symm_apply p.val

/-- The entire construction is legal on actual vectors, and its inverse-frame
image equals the standard incidence construction up to nonzero scale. -/
theorem pullback_construction (p q : Representative s hs)
    (e : ProjectiveArithmetic.Construction .point)
    (hv : Valid (ProjectiveArithmetic.frame (toNumber s hs p).val (toNumber s hs q).val) e) :
    Valid (CarriedArithmetic.stateFrame s hs p.val q.val) e ∧
    Equivalent (eval (ProjectiveArithmetic.frame (toNumber s hs p).val (toNumber s hs q).val) e)
      ((CarriedArithmetic.stateEquiv s hs).symm
        (eval (CarriedArithmetic.stateFrame s hs p.val q.val) e)) := by
  have h := CarriedArithmetic.carried_construction s hs
    (toNumber s hs p).val (toNumber s hs q).val e hv
  simp only [toNumber, LinearEquiv.apply_symm_apply] at h
  refine ⟨h.1, ?_⟩
  have he := equivalent_map (CarriedArithmetic.stateEquiv s hs).symm h.2
  simpa only [CarriedArithmetic.typedAction, LinearEquiv.symm_apply_apply] using he

theorem finite_of_number_equivalent (p : ProjectiveArithmetic.Number) {q : H}
    (h : Equivalent p.val q) : q 0 ≠ 0 ∧ q 2 = 0 :=
  ProjectiveArithmetic.finite_of_equivalent
    (ProjectiveArithmetic.equivalent_trans (ProjectiveArithmetic.number_equivalent p) h)

theorem add_comparison (p q : Representative s hs) :
    Equivalent (ProjectiveArithmetic.add (toNumber s hs p) (toNumber s hs q)).val
      ((CarriedArithmetic.stateEquiv s hs).symm
        (CarriedArithmetic.stateAdd s hs p.val q.val)) :=
  (pullback_construction s hs p q ProjectiveArithmetic.addConstruction
    (ProjectiveArithmetic.arithmetic_valid (toNumber s hs p) (toNumber s hs q)).1).2

theorem mul_comparison (p q : Representative s hs) :
    Equivalent (ProjectiveArithmetic.mul (toNumber s hs p) (toNumber s hs q)).val
      ((CarriedArithmetic.stateEquiv s hs).symm
        (CarriedArithmetic.stateMul s hs p.val q.val)) :=
  (pullback_construction s hs p q ProjectiveArithmetic.mulConstruction
    (ProjectiveArithmetic.arithmetic_valid (toNumber s hs p) (toNumber s hs q)).2.2.2).2

/-- Operation data is literal evaluation in the actual state calibration. -/
def representativeAdd (p q : Representative s hs) : Representative s hs :=
  ⟨CarriedArithmetic.stateAdd s hs p.val q.val,
    finite_of_number_equivalent _ (add_comparison s hs p q)⟩

def representativeMul (p q : Representative s hs) : Representative s hs :=
  ⟨CarriedArithmetic.stateMul s hs p.val q.val,
    finite_of_number_equivalent _ (mul_comparison s hs p q)⟩

def projectiveSetoid : Setoid (Representative s hs) where
  r p q := Equivalent p.val q.val
  iseqv := ⟨fun p => ProjectiveArithmetic.equivalent_refl p.val,
    fun h => ProjectiveArithmetic.equivalent_symm h,
    fun h₁ h₂ => ProjectiveArithmetic.equivalent_trans h₁ h₂⟩

abbrev Point := Quotient (projectiveSetoid s hs)

def classOf (p : Representative s hs) : Point s hs := Quotient.mk _ p

theorem classOf_eq_iff (p q : Representative s hs) :
    classOf s hs p = classOf s hs q ↔ Equivalent p.val q.val := Quotient.eq

def toStandard : Point s hs → ProjectiveInterpretation.Point :=
  Quotient.map (toNumber s hs)
    (fun _ _ h => equivalent_map (CarriedArithmetic.stateEquiv s hs).symm h)

def fromStandard : ProjectiveInterpretation.Point → Point s hs :=
  Quotient.map (fromNumber s hs)
    (fun _ _ h => equivalent_map (CarriedArithmetic.stateEquiv s hs) h)

theorem toStandard_classOf (p : Representative s hs) :
    toStandard s hs (classOf s hs p) = ProjectiveInterpretation.classOf (toNumber s hs p) := rfl

theorem fromStandard_classOf (p : ProjectiveArithmetic.Number) :
    fromStandard s hs (ProjectiveInterpretation.classOf p) = classOf s hs (fromNumber s hs p) := rfl

theorem toStandard_fromStandard (p : ProjectiveInterpretation.Point) :
    toStandard s hs (fromStandard s hs p) = p := by
  refine Quotient.inductionOn p ?_
  intro p
  change ProjectiveInterpretation.classOf (toNumber s hs (fromNumber s hs p)) = _
  rw [toNumber_fromNumber]
  rfl

theorem fromStandard_toStandard (p : Point s hs) :
    fromStandard s hs (toStandard s hs p) = p := by
  refine Quotient.inductionOn p ?_
  intro p
  change classOf s hs (fromNumber s hs (toNumber s hs p)) = _
  rw [fromNumber_toNumber]
  rfl

/-- The comparison is between two genuine projective quotients. -/
def projectiveEquiv : Point s hs ≃ ProjectiveInterpretation.Point where
  toFun := toStandard s hs
  invFun := fromStandard s hs
  left_inv := fromStandard_toStandard s hs
  right_inv := toStandard_fromStandard s hs

theorem toStandard_injective : Function.Injective (toStandard s hs) :=
  (projectiveEquiv s hs).injective

theorem representativeAdd_respects {p p' q q' : Representative s hs}
    (hp : Equivalent p.val p'.val) (hq : Equivalent q.val q'.val) :
    Equivalent (representativeAdd s hs p q).val (representativeAdd s hs p' q').val := by
  have he := ProjectiveArithmetic.equivalent_trans
    (ProjectiveArithmetic.equivalent_symm (add_comparison s hs p q))
    (ProjectiveArithmetic.equivalent_trans
      (ProjectiveInterpretation.add_respects (p := toNumber s hs p) (p' := toNumber s hs p')
        (q := toNumber s hs q) (q' := toNumber s hs q')
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm hp)
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm hq))
      (add_comparison s hs p' q'))
  simpa only [LinearEquiv.apply_symm_apply] using
    equivalent_map (CarriedArithmetic.stateEquiv s hs) he

theorem representativeMul_respects {p p' q q' : Representative s hs}
    (hp : Equivalent p.val p'.val) (hq : Equivalent q.val q'.val) :
    Equivalent (representativeMul s hs p q).val (representativeMul s hs p' q').val := by
  have he := ProjectiveArithmetic.equivalent_trans
    (ProjectiveArithmetic.equivalent_symm (mul_comparison s hs p q))
    (ProjectiveArithmetic.equivalent_trans
      (ProjectiveInterpretation.mul_respects (p := toNumber s hs p) (p' := toNumber s hs p')
        (q := toNumber s hs q) (q' := toNumber s hs q')
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm hp)
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm hq))
      (mul_comparison s hs p' q'))
  simpa only [LinearEquiv.apply_symm_apply] using
    equivalent_map (CarriedArithmetic.stateEquiv s hs) he

def add : Point s hs → Point s hs → Point s hs :=
  Quotient.map₂ (representativeAdd s hs)
    (fun _ _ hp _ _ hq => representativeAdd_respects s hs hp hq)

def mul : Point s hs → Point s hs → Point s hs :=
  Quotient.map₂ (representativeMul s hs)
    (fun _ _ hp _ _ hq => representativeMul_respects s hs hp hq)

theorem add_classOf (p q : Representative s hs) :
    add s hs (classOf s hs p) (classOf s hs q) = classOf s hs (representativeAdd s hs p q) := rfl

theorem mul_classOf (p q : Representative s hs) :
    mul s hs (classOf s hs p) (classOf s hs q) = classOf s hs (representativeMul s hs p q) := rfl

theorem toStandard_add (p q : Point s hs) :
    toStandard s hs (add s hs p q) =
      ProjectiveInterpretation.add (toStandard s hs p) (toStandard s hs q) := by
  refine Quotient.inductionOn₂ p q ?_
  intro p q
  apply (ProjectiveInterpretation.classOf_eq_iff _ _).mpr
  exact ProjectiveArithmetic.equivalent_symm (add_comparison s hs p q)

theorem toStandard_mul (p q : Point s hs) :
    toStandard s hs (mul s hs p q) =
      ProjectiveInterpretation.mul (toStandard s hs p) (toStandard s hs q) := by
  refine Quotient.inductionOn₂ p q ?_
  intro p q
  apply (ProjectiveInterpretation.classOf_eq_iff _ _).mpr
  exact ProjectiveArithmetic.equivalent_symm (mul_comparison s hs p q)

/-- A finite output of any checked canonical incidence tree is represented by
that same tree evaluated in the actual carried calibration. -/
def constructedRepresentative (p q : ProjectiveArithmetic.Number)
    (e : ProjectiveArithmetic.Construction .point)
    (hv : Valid (ProjectiveArithmetic.frame p.val q.val) e)
    (hf : eval (ProjectiveArithmetic.frame p.val q.val) e 0 ≠ 0 ∧
      eval (ProjectiveArithmetic.frame p.val q.val) e 2 = 0) : Representative s hs :=
  ⟨eval (CarriedArithmetic.stateFrame s hs
      (CarriedArithmetic.stateEquiv s hs p.val) (CarriedArithmetic.stateEquiv s hs q.val)) e, by
    apply finite_of_number_equivalent ⟨_, hf⟩
    have h := equivalent_map (CarriedArithmetic.stateEquiv s hs).symm
      (CarriedArithmetic.carried_construction s hs p.val q.val e hv).2
    simpa only [CarriedArithmetic.typedAction, LinearEquiv.symm_apply_apply] using h⟩

theorem constructedRepresentative_comparison (p q : ProjectiveArithmetic.Number)
    (e : ProjectiveArithmetic.Construction .point)
    (hv : Valid (ProjectiveArithmetic.frame p.val q.val) e)
    (hf : eval (ProjectiveArithmetic.frame p.val q.val) e 0 ≠ 0 ∧
      eval (ProjectiveArithmetic.frame p.val q.val) e 2 = 0) :
    toStandard s hs (classOf s hs (constructedRepresentative s hs p q e hv hf)) =
      ProjectiveInterpretation.classOf ⟨eval (ProjectiveArithmetic.frame p.val q.val) e, hf⟩ := by
  apply (ProjectiveInterpretation.classOf_eq_iff _ _).mpr
  apply ProjectiveArithmetic.equivalent_symm
  have h := equivalent_map (CarriedArithmetic.stateEquiv s hs).symm
    (CarriedArithmetic.carried_construction s hs p.val q.val e hv).2
  simpa only [CarriedArithmetic.typedAction, LinearEquiv.symm_apply_apply] using h

private theorem origin_valid :
    Valid (ProjectiveArithmetic.frame ProjectiveInterpretation.originRepresentative.val
      ProjectiveInterpretation.originRepresentative.val) ProjectiveArithmetic.O :=
  ProjectiveArithmetic.numberPoint_ne_zero 0

private theorem unit_valid :
    Valid (ProjectiveArithmetic.frame ProjectiveInterpretation.originRepresentative.val
      ProjectiveInterpretation.originRepresentative.val) ProjectiveArithmetic.I := by
  simp [ProjectiveArithmetic.I, ProjectiveArithmetic.xAxis, ProjectiveArithmetic.O,
    ProjectiveArithmetic.X, ProjectiveArithmetic.Y, ProjectiveArithmetic.S,
    Valid, eval, ProjectiveArithmetic.frame, _root_.cross_apply,
    Matrix.cons_eq_zero_iff]

/-- Literal origin incidence evaluated in the state calibration. -/
def originRepresentative : Representative s hs :=
  constructedRepresentative s hs ProjectiveInterpretation.originRepresentative
    ProjectiveInterpretation.originRepresentative ProjectiveArithmetic.O origin_valid
    ProjectiveInterpretation.originRepresentative.property

/-- Literal constructed I incidence evaluated in the state calibration. -/
def unitRepresentative : Representative s hs :=
  constructedRepresentative s hs ProjectiveInterpretation.originRepresentative
    ProjectiveInterpretation.originRepresentative ProjectiveArithmetic.I unit_valid
    ProjectiveArithmetic.unit.property

def zero : Point s hs := classOf s hs (originRepresentative s hs)
def one : Point s hs := classOf s hs (unitRepresentative s hs)

theorem toStandard_zero : toStandard s hs (zero s hs) = ProjectiveInterpretation.zero :=
  constructedRepresentative_comparison s hs _ _ _ origin_valid _

theorem toStandard_one : toStandard s hs (one s hs) = ProjectiveInterpretation.one :=
  constructedRepresentative_comparison s hs _ _ _ unit_valid _

theorem add_assoc (p q r : Point s hs) : add s hs (add s hs p q) r = add s hs p (add s hs q r) := by
  apply toStandard_injective s hs
  simp only [toStandard_add]
  exact ProjectiveInterpretation.add_assoc _ _ _

theorem add_comm (p q : Point s hs) : add s hs p q = add s hs q p := by
  apply toStandard_injective s hs
  simp only [toStandard_add]
  exact ProjectiveInterpretation.add_comm _ _

theorem add_zero (p : Point s hs) : add s hs p (zero s hs) = p := by
  apply toStandard_injective s hs
  simp only [toStandard_add, toStandard_zero, ProjectiveInterpretation.add_zero]

theorem mul_assoc (p q r : Point s hs) : mul s hs (mul s hs p q) r = mul s hs p (mul s hs q r) := by
  apply toStandard_injective s hs
  simp only [toStandard_mul]
  exact ProjectiveInterpretation.mul_assoc _ _ _

theorem mul_comm (p q : Point s hs) : mul s hs p q = mul s hs q p := by
  apply toStandard_injective s hs
  simp only [toStandard_mul]
  exact ProjectiveInterpretation.mul_comm _ _

theorem mul_one (p : Point s hs) : mul s hs p (one s hs) = p := by
  apply toStandard_injective s hs
  simp only [toStandard_mul, toStandard_one, ProjectiveInterpretation.mul_one]

theorem mul_zero (p : Point s hs) : mul s hs p (zero s hs) = zero s hs := by
  apply toStandard_injective s hs
  simp only [toStandard_mul, toStandard_zero, ProjectiveInterpretation.mul_zero]

theorem mul_add (p q r : Point s hs) :
    mul s hs p (add s hs q r) = add s hs (mul s hs p q) (mul s hs p r) := by
  apply toStandard_injective s hs
  simp only [toStandard_mul, toStandard_add]
  exact ProjectiveInterpretation.mul_add _ _ _

/-- All laws are proved for operations on actual-state projective points. -/
def interpretation : PolynomialSemanticsCore.Interpretation (Point s hs) where
  zero := zero s hs
  one := one s hs
  add := add s hs
  mul := mul s hs
  add_assoc := add_assoc s hs
  add_comm := add_comm s hs
  add_zero := add_zero s hs
  mul_assoc := mul_assoc s hs
  mul_comm := mul_comm s hs
  mul_one := mul_one s hs
  mul_zero := mul_zero s hs
  mul_add := mul_add s hs

/-- A coordinate comparison out of the actual projective quotient. -/
def readout (p : Point s hs) : ℂ := ProjectiveInterpretation.readout (toStandard s hs p)

theorem readout_classOf (p : Representative s hs) :
    readout s hs (classOf s hs p) = ProjectiveArithmetic.readout (toNumber s hs p) := rfl

theorem readout_injective : Function.Injective (readout s hs) :=
  ProjectiveInterpretation.readout_injective.comp (toStandard_injective s hs)

theorem readout_zero : readout s hs (zero s hs) = 0 := by
  simp only [readout, toStandard_zero, ProjectiveInterpretation.readout_zero]

theorem readout_one : readout s hs (one s hs) = 1 := by
  simp only [readout, toStandard_one, ProjectiveInterpretation.readout_one]

theorem readout_add (p q : Point s hs) : readout s hs (add s hs p q) = readout s hs p + readout s hs q := by
  simp only [readout, toStandard_add, ProjectiveInterpretation.readout_add]

theorem readout_mul (p q : Point s hs) : readout s hs (mul s hs p q) = readout s hs p * readout s hs q := by
  simp only [readout, toStandard_mul, ProjectiveInterpretation.readout_mul]

/-- Presentation only; never used to define addition or multiplication. -/
def ofComplex (a : ℂ) : Point s hs := fromStandard s hs (ProjectiveInterpretation.ofComplex a)

theorem readout_ofComplex (a : ℂ) : readout s hs (ofComplex s hs a) = a := by
  simp only [ofComplex, readout, toStandard_fromStandard, ProjectiveInterpretation.readout_ofComplex]

theorem readout_surjective : Function.Surjective (readout s hs) :=
  fun a => ⟨ofComplex s hs a, readout_ofComplex s hs a⟩

/-- The nonzero domain is intrinsic to the actual projective quotient. -/
theorem ne_zero_iff_readout (p : Point s hs) : p ≠ zero s hs ↔ readout s hs p ≠ 0 := by
  constructor
  · intro hp he
    exact hp (readout_injective s hs (he.trans (readout_zero s hs).symm))
  · intro hp he
    exact hp (he ▸ readout_zero s hs)

theorem ofComplex_ne_zero (a : ℂ) (ha : a ≠ 0) : ofComplex s hs a ≠ zero s hs :=
  (ne_zero_iff_readout s hs _).mpr ((readout_ofComplex s hs a).symm ▸ ha)

theorem division_comparison (p q : Representative s hs)
    (hq : ProjectiveArithmetic.readout (toNumber s hs q) ≠ 0) :
    Equivalent (ProjectiveReciprocal.division (toNumber s hs p) (toNumber s hs q) hq).val
      ((CarriedArithmetic.stateEquiv s hs).symm
        (eval (CarriedArithmetic.stateFrame s hs p.val q.val) ProjectiveReciprocal.divisionConstruction)) :=
  (pullback_construction s hs p q ProjectiveReciprocal.divisionConstruction
    (ProjectiveReciprocal.division_representatives_valid (toNumber s hs p) (toNumber s hs q) hq)).2

/-- Division also evaluates the combined incidence AST in the actual frame;
scalar division occurs only in comparison theorems. -/
def representativeDivision (p q : Representative s hs)
    (hq : ProjectiveArithmetic.readout (toNumber s hs q) ≠ 0) : Representative s hs :=
  ⟨eval (CarriedArithmetic.stateFrame s hs p.val q.val) ProjectiveReciprocal.divisionConstruction,
    finite_of_number_equivalent _ (division_comparison s hs p q hq)⟩

theorem representativeDivision_valid (p q : Representative s hs)
    (hq : ProjectiveArithmetic.readout (toNumber s hs q) ≠ 0) :
    Valid (CarriedArithmetic.stateFrame s hs p.val q.val) ProjectiveReciprocal.divisionConstruction :=
  (pullback_construction s hs p q ProjectiveReciprocal.divisionConstruction
    (ProjectiveReciprocal.division_representatives_valid (toNumber s hs p) (toNumber s hs q) hq)).1

theorem representativeDivision_respects (p p' q q' : Representative s hs)
    (hq : ProjectiveArithmetic.readout (toNumber s hs q) ≠ 0)
    (hq' : ProjectiveArithmetic.readout (toNumber s hs q') ≠ 0)
    (hp : Equivalent p.val p'.val) (heq : Equivalent q.val q'.val) :
    Equivalent (representativeDivision s hs p q hq).val
      (representativeDivision s hs p' q' hq').val := by
  have he := ProjectiveArithmetic.equivalent_trans
    (ProjectiveArithmetic.equivalent_symm (division_comparison s hs p q hq))
    (ProjectiveArithmetic.equivalent_trans
      (ProjectiveReciprocal.division_respects (toNumber s hs p) (toNumber s hs p')
        (toNumber s hs q) (toNumber s hs q') hq hq'
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm hp)
        (equivalent_map (CarriedArithmetic.stateEquiv s hs).symm heq))
      (division_comparison s hs p' q' hq'))
  simpa only [LinearEquiv.apply_symm_apply] using
    equivalent_map (CarriedArithmetic.stateEquiv s hs) he

/-- Dependent quotient recursion lifts actual incidence division on its exact
nonzero denominator domain, without selecting a representative. -/
def division (p q : Point s hs) (hq : q ≠ zero s hs) : Point s hs :=
  Quotient.hrecOn₂ (φ := fun _ q => q ≠ zero s hs → Point s hs) p q
    (fun a b (hb : classOf s hs b ≠ zero s hs) =>
      classOf s hs (representativeDivision s hs a b ((ne_zero_iff_readout s hs _).mp hb)))
    (fun a b a' b' ha hb => Function.hfunext
      (congrArg (fun z : Point s hs => z ≠ zero s hs)
        (show classOf s hs b = classOf s hs b' from Quotient.sound hb))
      fun h h' _ => heq_of_eq (Quotient.sound
        (representativeDivision_respects s hs a a' b b'
          ((ne_zero_iff_readout s hs _).mp h) ((ne_zero_iff_readout s hs _).mp h') ha hb))) hq

theorem division_classOf (p q : Representative s hs) (hq : classOf s hs q ≠ zero s hs) :
    division s hs (classOf s hs p) (classOf s hs q) hq =
      classOf s hs (representativeDivision s hs p q ((ne_zero_iff_readout s hs _).mp hq)) := rfl

theorem toStandard_ne_zero (p : Point s hs) (hp : p ≠ zero s hs) :
    toStandard s hs p ≠ ProjectiveInterpretation.zero := by
  intro he
  exact hp (toStandard_injective s hs (he.trans (toStandard_zero s hs).symm))

theorem toStandard_division (p q : Point s hs) (hq : q ≠ zero s hs) :
    toStandard s hs (division s hs p q hq) =
      ProjectiveInterpretation.division (toStandard s hs p) (toStandard s hs q)
        (toStandard_ne_zero s hs q hq) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      apply (ProjectiveInterpretation.classOf_eq_iff _ _).mpr
      exact ProjectiveArithmetic.equivalent_symm
        (division_comparison s hs p q ((ne_zero_iff_readout s hs _).mp hq))

theorem readout_division (p q : Point s hs) (hq : q ≠ zero s hs) :
    readout s hs (division s hs p q hq) = readout s hs p / readout s hs q := by
  simp only [readout, toStandard_division, ProjectiveInterpretation.readout_division]

theorem toStandard_evaluate (values : Nat → Point s hs) (word : ProductCertificateCore.Word) :
    toStandard s hs (ProductCertificateCore.evaluate (interpretation s hs) values word) =
      ProductCertificateCore.evaluate ProjectiveInterpretation.interpretation
        (fun n => toStandard s hs (values n)) word := by
  induction word with
  | nil => exact toStandard_one s hs
  | cons n word ih =>
      change toStandard s hs (mul s hs (values n)
        (ProductCertificateCore.evaluate (interpretation s hs) values word)) = _
      rw [toStandard_mul, ih]
      rfl

theorem readout_evaluate (values : Nat → Point s hs) (word : ProductCertificateCore.Word) :
    readout s hs (ProductCertificateCore.evaluate (interpretation s hs) values word) =
      ProductCertificateCore.evaluate KernelFromCore.complexInterpretation
        (fun n => readout s hs (values n)) word := by
  unfold readout
  rw [toStandard_evaluate, ProjectiveInterpretation.readout_evaluate]

/-- Any proved multiplicity formula is interpreted in the same actual datum. -/
theorem product_of_formula (values : Nat → Point s hs) (p q : ProductCertificateCore.Word)
    (h : CubicCheckerCore.Holds (ProductCertificateCore.formulaFor p q)) :
    ProductCertificateCore.evaluate (interpretation s hs) values p =
      ProductCertificateCore.evaluate (interpretation s hs) values q :=
  ProductCertificateCore.product_of_formula (interpretation s hs) values p q h

theorem certified_product (values : Nat → Point s hs) (p q : ProductCertificateCore.Word)
    (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ProductCertificateCore.formulaFor p q) = true) :
    ProductCertificateCore.evaluate (interpretation s hs) values p =
      ProductCertificateCore.evaluate (interpretation s hs) values q :=
  ProductCertificateCore.certified_product (interpretation s hs) values p q certificate h

include s hs in
theorem complex_product_of_formula (values : Nat → ℂ) (p q : ProductCertificateCore.Word)
    (h : CubicCheckerCore.Holds (ProductCertificateCore.formulaFor p q)) :
    ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values p =
      ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values q := by
  have he := congrArg (readout s hs)
    (product_of_formula s hs (fun n => ofComplex s hs (values n)) p q h)
  simpa only [readout_evaluate, readout_ofComplex] using he

end Concise.CarriedInterpretation

