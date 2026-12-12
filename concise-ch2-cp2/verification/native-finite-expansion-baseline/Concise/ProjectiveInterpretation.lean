import Concise.ProjectiveArithmetic
import Concise.ProjectiveReciprocal
import Concise.ProductCertificateCore
import Concise.KernelFromCore

/-!
A genuine projective quotient interpreting the finite product certificates.

The carrier is the quotient of finite homogeneous number-line representatives
by nonzero projective scaling. Addition and multiplication are lifted from the
actual checked incidence constructions, not transported backwards from scalar
arithmetic. Zero is the frame origin and one is the constructed unit point I.
Every law of PolynomialSemanticsCore.Interpretation is proved here.

The scalar readout is a comparison map used in those proofs. Thus this remains
geometric recovery in the existing complex model and its full projective
extension, not a foundation-free construction of the field. Quotient.sound
and the current scalar/library dependencies are retained explicitly; the
Init-only certificate core does not erase these interpretation dependencies.
No claim places every arithmetic representative or auxiliary incidence inside
the noncompact ball, and no internal geometric TraceProof language is asserted.
-/

noncomputable section
namespace Concise.ProjectiveInterpretation


/-- The equivalence relation is actual nonzero homogeneous rescaling. -/
def projectiveSetoid : Setoid ProjectiveArithmetic.Number where
  r p q := ProjectiveArithmetic.Equivalent p.val q.val
  iseqv := ⟨fun p => ProjectiveArithmetic.equivalent_refl p.val,
    fun h => ProjectiveArithmetic.equivalent_symm h, fun h₁ h₂ => ProjectiveArithmetic.equivalent_trans h₁ h₂⟩

/-- This is a projective quotient, not an abbreviation for the scalar field. -/
abbrev Point := Quotient projectiveSetoid

def classOf (p : ProjectiveArithmetic.Number) : Point := Quotient.mk projectiveSetoid p

theorem classOf_eq_iff (p q : ProjectiveArithmetic.Number) :
    classOf p = classOf q ↔ ProjectiveArithmetic.Equivalent p.val q.val :=
  Quotient.eq

theorem add_respects {p p' q q' : ProjectiveArithmetic.Number}
    (hp : ProjectiveArithmetic.Equivalent p.val p'.val) (hq : ProjectiveArithmetic.Equivalent q.val q'.val) :
    ProjectiveArithmetic.Equivalent (ProjectiveArithmetic.add p q).val (ProjectiveArithmetic.add p' q').val := by
  apply (ProjectiveArithmetic.equivalent_iff_readout _ _).mpr
  rw [ProjectiveArithmetic.add_readout, ProjectiveArithmetic.add_readout,
    (ProjectiveArithmetic.equivalent_iff_readout _ _).mp hp, (ProjectiveArithmetic.equivalent_iff_readout _ _).mp hq]

theorem mul_respects {p p' q q' : ProjectiveArithmetic.Number}
    (hp : ProjectiveArithmetic.Equivalent p.val p'.val) (hq : ProjectiveArithmetic.Equivalent q.val q'.val) :
    ProjectiveArithmetic.Equivalent (ProjectiveArithmetic.mul p q).val (ProjectiveArithmetic.mul p' q').val := by
  apply (ProjectiveArithmetic.equivalent_iff_readout _ _).mpr
  rw [ProjectiveArithmetic.mul_readout, ProjectiveArithmetic.mul_readout,
    (ProjectiveArithmetic.equivalent_iff_readout _ _).mp hp, (ProjectiveArithmetic.equivalent_iff_readout _ _).mp hq]

/-- Lift the checked geometric construction itself to projective classes. -/
def add : Point → Point → Point :=
  Quotient.map₂ ProjectiveArithmetic.add (fun _ _ hp _ _ hq => add_respects hp hq)

def mul : Point → Point → Point :=
  Quotient.map₂ ProjectiveArithmetic.mul (fun _ _ hp _ _ hq => mul_respects hp hq)

theorem add_classOf (p q : ProjectiveArithmetic.Number) : add (classOf p) (classOf q) = classOf (ProjectiveArithmetic.add p q) := rfl

theorem mul_classOf (p q : ProjectiveArithmetic.Number) : mul (classOf p) (classOf q) = classOf (ProjectiveArithmetic.mul p q) := rfl

/-- The additive origin is evaluated from the same chosen geometric frame. -/
def originRepresentative : ProjectiveArithmetic.Number :=
  ⟨ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates 0 0) ProjectiveArithmetic.O, by
    simp [ProjectiveArithmetic.O, ProjectiveArithmetic.Construction.eval, ProjectiveArithmetic.coordinates, ProjectiveArithmetic.frame]⟩

def zero : Point := classOf originRepresentative
def one : Point := classOf ProjectiveArithmetic.unit

/-- Readout is only a well-defined map out of the projective quotient. -/
def readout : Point → ℂ :=
  Quotient.lift ProjectiveArithmetic.readout (fun p q h => (ProjectiveArithmetic.equivalent_iff_readout p q).mp h)

theorem readout_classOf (p : ProjectiveArithmetic.Number) : readout (classOf p) = ProjectiveArithmetic.readout p := rfl

theorem readout_injective : Function.Injective readout := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro p q h
  exact Quotient.sound ((ProjectiveArithmetic.equivalent_iff_readout p q).mpr h)

theorem readout_zero : readout zero = 0 := by
  simp [zero, readout_classOf, originRepresentative, ProjectiveArithmetic.readout, ProjectiveArithmetic.O,
    ProjectiveArithmetic.Construction.eval, ProjectiveArithmetic.coordinates, ProjectiveArithmetic.frame]

theorem readout_one : readout one = 1 := ProjectiveArithmetic.unit_readout

theorem readout_add (p q : Point) : readout (add p q) = readout p + readout q := by
  refine Quotient.inductionOn₂ p q ?_
  exact ProjectiveArithmetic.add_readout

theorem readout_mul (p q : Point) : readout (mul p q) = readout p * readout q := by
  refine Quotient.inductionOn₂ p q ?_
  exact ProjectiveArithmetic.mul_readout

/-- The domain is intrinsic to the quotient, with a scalar comparison theorem. -/
theorem ne_zero_iff_readout (p : Point) : p ≠ zero ↔ readout p ≠ 0 := by
  constructor
  · intro hp hread
    exact hp (readout_injective (hread.trans readout_zero.symm))
  · intro hp hzero
    exact hp (hzero ▸ readout_zero)

/-- Dependent quotient recursion lifts the actual reciprocal incidence AST.
The heterogeneous function equality checks both the transported domain proof
and projective independence of the result; no representative is chosen. -/
def reciprocal (p : Point) (hp : p ≠ zero) : Point :=
  Quotient.hrecOn p
    (fun a (ha : classOf a ≠ zero) =>
      classOf (ProjectiveReciprocal.reciprocal a ((ne_zero_iff_readout _).mp ha)))
    (fun a b hab => Function.hfunext
      (congrArg (fun z : Point => z ≠ zero) (show classOf a = classOf b from Quotient.sound hab))
      fun ha hb _ => heq_of_eq (Quotient.sound
        (ProjectiveReciprocal.reciprocal_respects a b
          ((ne_zero_iff_readout _).mp ha) ((ne_zero_iff_readout _).mp hb) hab))) hp

theorem reciprocal_classOf (p : ProjectiveArithmetic.Number) (hp : classOf p ≠ zero) :
    reciprocal (classOf p) hp =
      classOf (ProjectiveReciprocal.reciprocal p ((ne_zero_iff_readout _).mp hp)) := rfl

/-- Division lifts the combined join/meet AST, rather than using scalar division
to define a quotient point. Its dependent nonzero domain is checked on classes. -/
def division (p q : Point) (hq : q ≠ zero) : Point :=
  Quotient.hrecOn₂ (φ := fun _ q => q ≠ zero → Point) p q
    (fun a b (hb : classOf b ≠ zero) =>
      classOf (ProjectiveReciprocal.division a b ((ne_zero_iff_readout _).mp hb)))
    (fun a b a' b' ha hb => Function.hfunext
      (congrArg (fun z : Point => z ≠ zero) (show classOf b = classOf b' from Quotient.sound hb))
      fun h h' _ => heq_of_eq (Quotient.sound
        (ProjectiveReciprocal.division_respects a a' b b'
          ((ne_zero_iff_readout _).mp h) ((ne_zero_iff_readout _).mp h') ha hb))) hq

theorem division_classOf (p q : ProjectiveArithmetic.Number) (hq : classOf q ≠ zero) :
    division (classOf p) (classOf q) hq =
      classOf (ProjectiveReciprocal.division p q ((ne_zero_iff_readout _).mp hq)) := rfl

theorem readout_reciprocal (p : Point) (hp : p ≠ zero) :
    readout (reciprocal p hp) = (readout p)⁻¹ := by
  induction p using Quotient.inductionOn with
  | _ p => exact ProjectiveReciprocal.reciprocal_readout p _

theorem readout_division (p q : Point) (hq : q ≠ zero) :
    readout (division p q hq) = readout p / readout q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q => exact ProjectiveReciprocal.division_readout p q _

theorem reciprocal_ne_zero (p : Point) (hp : p ≠ zero) : reciprocal p hp ≠ zero := by
  apply (ne_zero_iff_readout _).mpr
  rw [readout_reciprocal]
  exact inv_ne_zero ((ne_zero_iff_readout _).mp hp)

theorem reciprocal_involutive (p : Point) (hp : p ≠ zero) :
    reciprocal (reciprocal p hp) (reciprocal_ne_zero p hp) = p := by
  induction p using Quotient.inductionOn with
  | _ p => exact Quotient.sound (ProjectiveReciprocal.reciprocal_involutive p _)

theorem reciprocal_mul (p : Point) (hp : p ≠ zero) : mul (reciprocal p hp) p = one := by
  induction p using Quotient.inductionOn with
  | _ p => exact Quotient.sound (ProjectiveReciprocal.reciprocal_mul p _)

theorem mul_reciprocal (p : Point) (hp : p ≠ zero) : mul p (reciprocal p hp) = one := by
  induction p using Quotient.inductionOn with
  | _ p => exact Quotient.sound (ProjectiveReciprocal.mul_reciprocal p _)

theorem division_eq_mul_reciprocal (p q : Point) (hq : q ≠ zero) :
    division p q hq = mul p (reciprocal q hq) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q => exact Quotient.sound (ProjectiveReciprocal.division_eq_mul_reciprocal p q _)

theorem division_mul_cancel (p q : Point) (hq : q ≠ zero) :
    mul (division p q hq) q = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q => exact Quotient.sound (ProjectiveReciprocal.division_mul_cancel p q _)

theorem mul_division_cancel (p q : Point) (hq : q ≠ zero) :
    division (mul p q) q hq = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q => exact Quotient.sound (ProjectiveReciprocal.mul_division_cancel p q _)

theorem mul_ne_zero (p q : Point) (hp : p ≠ zero) (hq : q ≠ zero) : mul p q ≠ zero := by
  apply (ne_zero_iff_readout _).mpr
  rw [readout_mul]
  exact _root_.mul_ne_zero ((ne_zero_iff_readout _).mp hp) ((ne_zero_iff_readout _).mp hq)

/-- Cancellation is equality in the genuine quotient of constructed geometric
numbers. The output denominator is derived nonzero from the exact inputs. -/
theorem division_common_factor_cancel (s p q : Point) (hs : s ≠ zero) (hq : q ≠ zero) :
    division (mul s p) (mul s q) (mul_ne_zero s q hs hq) = division p q hq := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        exact Quotient.sound (ProjectiveReciprocal.division_common_factor_cancel s p q
          ((ne_zero_iff_readout _).mp hs) ((ne_zero_iff_readout _).mp hq))

theorem add_assoc (p q r : Point) : add (add p q) r = add p (add q r) := by
  apply readout_injective
  simp only [readout_add]
  exact _root_.add_assoc _ _ _

theorem add_comm (p q : Point) : add p q = add q p := by
  apply readout_injective
  simp only [readout_add]
  exact _root_.add_comm _ _

theorem add_zero (p : Point) : add p zero = p := by
  apply readout_injective
  simp only [readout_add, readout_zero, _root_.add_zero]

theorem mul_assoc (p q r : Point) : mul (mul p q) r = mul p (mul q r) := by
  apply readout_injective
  simp only [readout_mul]
  exact _root_.mul_assoc _ _ _

theorem mul_comm (p q : Point) : mul p q = mul q p := by
  apply readout_injective
  simp only [readout_mul]
  exact _root_.mul_comm _ _

theorem mul_one (p : Point) : mul p one = p := by
  apply readout_injective
  simp only [readout_mul, readout_one, _root_.mul_one]

theorem mul_zero (p : Point) : mul p zero = zero := by
  apply readout_injective
  simp only [readout_mul, readout_zero, MulZeroClass.mul_zero]

theorem mul_add (p q r : Point) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply readout_injective
  simp only [readout_mul, readout_add]
  exact _root_.mul_add _ _ _

/-- All law fields are discharged for the quotient's incidence operations. -/
def interpretation : PolynomialSemanticsCore.Interpretation Point where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_zero := mul_zero
  mul_add := mul_add

/-- Every prescribed scalar coordinate has a finite projective representative.
This presentation map is not used to define the quotient operations. -/
def ofComplex (a : ℂ) : Point :=
  classOf ⟨ProjectiveArithmetic.numberPoint a, by simp [ProjectiveArithmetic.numberPoint]⟩

theorem readout_ofComplex (a : ℂ) : readout (ofComplex a) = a := by
  simp [ofComplex, readout_classOf, ProjectiveArithmetic.readout, ProjectiveArithmetic.numberPoint]

theorem readout_surjective : Function.Surjective readout :=
  fun a => ⟨ofComplex a, readout_ofComplex a⟩

/-- Coordinate presentation preserves the exact nonzero geometric domain. -/
theorem ofComplex_ne_zero (a : ℂ) (ha : a ≠ 0) : ofComplex a ≠ zero :=
  (ne_zero_iff_readout _).mpr ((readout_ofComplex a).symm ▸ ha)

/-- Scalar cancellation is recovered by reading out the equality of actual
quotient divisions. This is a geometric-operation bridge, with the existing
complex-field model still used to prove its laws. -/
theorem complex_division_common_factor_cancel (s p q : ℂ) (hs : s ≠ 0) (hq : q ≠ 0) :
    (s * p) / (s * q) = p / q := by
  have hprojective := division_common_factor_cancel (ofComplex s) (ofComplex p) (ofComplex q)
    (ofComplex_ne_zero s hs) (ofComplex_ne_zero q hq)
  have hreadout := congrArg readout hprojective
  simpa only [readout_division, readout_mul, readout_ofComplex] using hreadout

/-- Product evaluation uses the actual lifted geometric multiplication. -/
theorem readout_evaluate (values : Nat → Point) (word : ProductCertificateCore.Word) :
    readout (ProductCertificateCore.evaluate interpretation values word) =
      ProductCertificateCore.evaluate KernelFromCore.complexInterpretation (fun n => readout (values n)) word := by
  induction word with
  | nil => exact readout_one
  | cons n word ih =>
      change readout (mul (values n) (ProductCertificateCore.evaluate interpretation values word)) =
        readout (values n) * ProductCertificateCore.evaluate KernelFromCore.complexInterpretation
          (fun n => readout (values n)) word
      rw [readout_mul, ih]

/-- A proved multiplicity formula entails equality of projective products;
there are no unproved interpretation-law parameters at this endpoint. -/
theorem product_of_formula (values : Nat → Point) (p q : ProductCertificateCore.Word)
    (h : CubicCheckerCore.Holds (ProductCertificateCore.formulaFor p q)) :
    ProductCertificateCore.evaluate interpretation values p =
      ProductCertificateCore.evaluate interpretation values q :=
  ProductCertificateCore.product_of_formula interpretation values p q h

/-- Any accepted count certificate entails the same geometric product equality. -/
theorem certified_product (values : Nat → Point) (p q : ProductCertificateCore.Word)
    (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ProductCertificateCore.formulaFor p q) = true) :
    ProductCertificateCore.evaluate interpretation values p = ProductCertificateCore.evaluate interpretation values q :=
  ProductCertificateCore.certified_product interpretation values p q certificate h

/-- The literal computationally accepted numerator certificate is interpreted. -/
theorem numerator_product (values : Nat → Point) :
    ProductCertificateCore.evaluate interpretation values ProductCertificateCore.numerator = ProductCertificateCore.evaluate interpretation values ProductCertificateCore.collected :=
  certified_product values ProductCertificateCore.numerator ProductCertificateCore.collected ProductCertificateCore.numeratorCertificate ProductCertificateCore.numerator_accepted

/-- The literal computationally accepted denominator certificate is interpreted. -/
theorem denominator_product (values : Nat → Point) :
    ProductCertificateCore.evaluate interpretation values ProductCertificateCore.denominator = ProductCertificateCore.evaluate interpretation values ProductCertificateCore.collected :=
  certified_product values ProductCertificateCore.denominator ProductCertificateCore.collected ProductCertificateCore.denominatorCertificate ProductCertificateCore.denominator_accepted

theorem numerator_factorization (values : Nat → Point) :
    ProductCertificateCore.evaluate interpretation values ProductCertificateCore.numerator =
      mul (mul (mul (mul (values 0) (values 2)) (values 1)) (values 3))
        (mul (values 4) (values 5)) :=
  (numerator_product values).trans (ProductCertificateCore.collected_evaluation interpretation values)

theorem denominator_factorization (values : Nat → Point) :
    ProductCertificateCore.evaluate interpretation values ProductCertificateCore.denominator =
      mul (mul (mul (mul (values 0) (values 2)) (values 1)) (values 3))
        (mul (values 4) (values 5)) :=
  (denominator_product values).trans (ProductCertificateCore.collected_evaluation interpretation values)

/-- Existing complex word values are recovered from the GEOMETRIC product
equality. This generic formula bridge has no concrete-certificate dependency. -/
theorem complex_product_of_formula (values : Nat → ℂ) (p q : ProductCertificateCore.Word)
    (h : CubicCheckerCore.Holds (ProductCertificateCore.formulaFor p q)) :
    ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values p =
      ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values q := by
  have hprojective := product_of_formula (fun n => ofComplex (values n)) p q h
  have hreadout := congrArg readout hprojective
  simpa only [readout_evaluate, readout_ofComplex] using hreadout

theorem complex_certified_product (values : Nat → ℂ) (p q : ProductCertificateCore.Word)
    (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ProductCertificateCore.formulaFor p q) = true) :
    ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values p =
      ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values q := by
  have hprojective := certified_product (fun n => ofComplex (values n)) p q certificate h
  have hreadout := congrArg readout hprojective
  simpa only [readout_evaluate, readout_ofComplex] using hreadout

theorem complex_numerator_factorization (values : Nat → ℂ) :
    ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values ProductCertificateCore.numerator =
      (((values 0 * values 2) * values 1) * values 3) * (values 4 * values 5) := by
  have h := congrArg readout (numerator_factorization (fun n => ofComplex (values n)))
  simpa only [readout_evaluate, readout_mul, readout_ofComplex] using h

theorem complex_denominator_factorization (values : Nat → ℂ) :
    ProductCertificateCore.evaluate KernelFromCore.complexInterpretation values ProductCertificateCore.denominator =
      (((values 0 * values 2) * values 1) * values 3) * (values 4 * values 5) := by
  have h := congrArg readout (denominator_factorization (fun n => ofComplex (values n)))
  simpa only [readout_evaluate, readout_mul, readout_ofComplex] using h

end Concise.ProjectiveInterpretation
