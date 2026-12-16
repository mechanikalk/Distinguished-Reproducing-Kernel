import Concise.ProjectiveArithmetic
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
