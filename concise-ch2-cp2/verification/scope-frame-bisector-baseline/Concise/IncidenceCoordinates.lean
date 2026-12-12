import Concise.IncidenceCertificateCore
import Concise.ProjectiveConstruction
import Concise.ComplexInterpretation

/-!
Bridge from checked finite polynomial coefficients to the exact existing
addition/multiplication incidence ASTs. The core certificate supplies every
coefficient equality; the complex interpretation and signed subtraction laws
are proved here in the existing field model. Existing coordinate identities are
not used. Nondegeneracy remains the separately proved actual geometry condition.
-/
noncomputable section
namespace Concise.IncidenceCoordinates

open Matrix IncidenceCertificateCore

def geometryKind : Kind → ProjectiveArithmetic.Kind
  | .point => .point
  | .line => .line

def geometryAtom : Atom → ProjectiveArithmetic.Atom
  | .origin => .origin
  | .xInfinity => .xInfinity
  | .yInfinity => .yInfinity
  | .calibration => .calibration
  | .left => .left
  | .right => .right

def geometryConstruction : {k : Kind} → Construction k →
    ProjectiveArithmetic.Construction (geometryKind k)
  | _, .atom a => .atom (geometryAtom a)
  | _, .join p q => .join (geometryConstruction p) (geometryConstruction q)
  | _, .meet p q => .meet (geometryConstruction p) (geometryConstruction q)

/-- These are equal syntax trees, not merely coordinate-equivalent formulas. -/
theorem addition_exact_syntax : geometryConstruction addConstruction =
    ProjectiveArithmetic.addConstruction := rfl

theorem multiplication_exact_syntax : geometryConstruction mulConstruction =
    ProjectiveArithmetic.mulConstruction := rfl

def value (x y : ℂ) (p : SignedPolynomial) : ℂ :=
  PolynomialSemanticsCore.evaluate KernelFromCore.complexInterpretation x y p.1 -
    PolynomialSemanticsCore.evaluate KernelFromCore.complexInterpretation x y p.2

theorem value_zero (x y : ℂ) : value x y sZero = 0 := by
  simp [value, sZero, PolynomialSemanticsCore.evaluate, KernelFromCore.complexInterpretation]

theorem value_one (x y : ℂ) : value x y sOne = 1 := by
  simp [value, sOne, PolynomialSemanticsCore.evaluate, PolynomialSemanticsCore.monomial,
    PolynomialSemanticsCore.power, KernelFromCore.complexInterpretation]

theorem value_x (x y : ℂ) : value x y sX = x := by
  simp [value, sX, PolynomialSemanticsCore.evaluate, PolynomialSemanticsCore.monomial,
    PolynomialSemanticsCore.power, KernelFromCore.complexInterpretation]

theorem value_y (x y : ℂ) : value x y sY = y := by
  simp [value, sY, PolynomialSemanticsCore.evaluate, PolynomialSemanticsCore.monomial,
    PolynomialSemanticsCore.power, KernelFromCore.complexInterpretation]

theorem value_add (x y : ℂ) (p q : SignedPolynomial) :
    value x y (sAdd p q) = value x y p + value x y q := by
  simp only [value, sAdd, PolynomialSemanticsCore.evaluate_append]
  change (_ + _) - (_ + _) = _ - _ + (_ - _)
  ring

theorem value_sub (x y : ℂ) (p q : SignedPolynomial) :
    value x y (sSub p q) = value x y p - value x y q := by
  simp only [value, sSub, PolynomialSemanticsCore.evaluate_append]
  change (_ + _) - (_ + _) = _ - _ - (_ - _)
  ring

theorem value_mul (x y : ℂ) (p q : SignedPolynomial) :
    value x y (sMul p q) = value x y p * value x y q := by
  simp only [value, sMul, PolynomialSemanticsCore.evaluate_append,
    PolynomialSemanticsCore.evaluate_multiply]
  change (_ * _ + _ * _) - (_ * _ + _ * _) = (_ - _) * (_ - _)
  ring

def vectorValue (x y : ℂ) (p : Triple SignedPolynomial) : ProjectiveArithmetic.H :=
  ![value x y p.1, value x y p.2.1, value x y p.2.2]

theorem cross_meaning (x y : ℂ) (p q : Triple SignedPolynomial) :
    vectorValue x y (cross p q) = crossProduct (vectorValue x y p) (vectorValue x y q) := by
  simp [vectorValue, cross, value_sub, value_mul, cross_apply]

theorem frame_meaning (x y : ℂ) (a : Atom) :
    vectorValue x y (symbolicFrame a) =
      ProjectiveArithmetic.coordinates x y (geometryAtom a) := by
  cases a <;> simp [symbolicFrame, geometryAtom, vectorValue,
    ProjectiveArithmetic.coordinates, ProjectiveArithmetic.frame,
    ProjectiveArithmetic.numberPoint, value_zero, value_one, value_x, value_y]

/-- Generic semantic compatibility covers every join and meet node. -/
theorem construction_meaning (x y : ℂ) {k : Kind} (e : Construction k) :
    vectorValue x y (eval symbolicFrame e) =
      ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
        (geometryConstruction e) := by
  induction e with
  | atom a => exact frame_meaning x y a
  | join p q hp hq =>
    change vectorValue x y (cross (eval symbolicFrame p) (eval symbolicFrame q)) = _
    rw [cross_meaning, hp, hq]
    rfl
  | meet p q hp hq =>
    change vectorValue x y (cross (eval symbolicFrame p) (eval symbolicFrame q)) = _
    rw [cross_meaning, hp, hq]
    rfl

theorem value_of_balanced (x y : ℂ) (p q : SignedPolynomial)
    (h : IncidenceCertificateCore.Balanced KernelFromCore.complexInterpretation x y p q) :
    value x y p = value x y q := by
  unfold IncidenceCertificateCore.Balanced balancedLeft balancedRight at h
  rw [PolynomialSemanticsCore.evaluate_append, PolynomialSemanticsCore.evaluate_append] at h
  change _ + _ = _ + _ at h
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

theorem vector_of_balanced (x y : ℂ) (p q : Triple SignedPolynomial)
    (h : IncidenceCertificateCore.Balanced KernelFromCore.complexInterpretation x y p.1 q.1 ∧
      IncidenceCertificateCore.Balanced KernelFromCore.complexInterpretation x y p.2.1 q.2.1 ∧
      IncidenceCertificateCore.Balanced KernelFromCore.complexInterpretation x y p.2.2 q.2.2) :
    vectorValue x y p = vectorValue x y q := by
  have h0 := value_of_balanced x y p.1 q.1 h.1
  have h1 := value_of_balanced x y p.2.1 q.2.1 h.2.1
  have h2 := value_of_balanced x y p.2.2 q.2.2 h.2.2
  simp only [vectorValue, h0, h1, h2]

/-- Formula truth is sufficient, including truth recovered from an arbitrary
accepted inherited code. No pre-existing coordinate theorem is used. -/
theorem addition_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds additionFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.addConstruction = ProjectiveArithmetic.numberPoint (x + y) := by
  have ht := triple_of_truth KernelFromCore.complexInterpretation x y addOutput addTarget h
  have hv := vector_of_balanced x y addOutput addTarget ht
  change vectorValue x y (eval symbolicFrame addConstruction) = _ at hv
  rw [construction_meaning, addition_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, addTarget, ProjectiveArithmetic.numberPoint,
    value_one, value_add, value_x, value_y, value_zero])

theorem multiplication_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds multiplicationFormula) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.mulConstruction = ProjectiveArithmetic.numberPoint (x * y) := by
  have ht := triple_of_truth KernelFromCore.complexInterpretation x y mulOutput mulTarget h
  have hv := vector_of_balanced x y mulOutput mulTarget ht
  change vectorValue x y (eval symbolicFrame mulConstruction) = _ at hv
  rw [construction_meaning, multiplication_exact_syntax] at hv
  exact hv.trans (by simp [vectorValue, mulTarget, ProjectiveArithmetic.numberPoint,
    value_one, value_mul, value_x, value_y, value_zero])

/-- Any accepted core coefficient certificate entails the geometric identity. -/
theorem addition_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate additionFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.addConstruction = ProjectiveArithmetic.numberPoint (x + y) :=
  addition_of_formula x y (CubicCheckerCore.check_sound certificate additionFormula h)

theorem multiplication_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate multiplicationFormula = true) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.mulConstruction = ProjectiveArithmetic.numberPoint (x * y) :=
  multiplication_of_formula x y (CubicCheckerCore.check_sound certificate multiplicationFormula h)

/-- Computed certificate acceptance supplies the coefficient premise, while
the existing independent validity proof discharges every geometric join/meet. -/
theorem addition_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.addConstruction ∧
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.addConstruction = ProjectiveArithmetic.numberPoint (x + y) :=
  ⟨ProjectiveArithmetic.add_valid x y,
    addition_of_accepted x y additionCertificate addition_accepted⟩

theorem multiplication_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.mulConstruction ∧
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y)
      ProjectiveArithmetic.mulConstruction = ProjectiveArithmetic.numberPoint (x * y) :=
  ⟨ProjectiveArithmetic.mul_valid x y,
    multiplication_of_accepted x y multiplicationCertificate multiplication_accepted⟩

end Concise.IncidenceCoordinates
