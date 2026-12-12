import NativeGaussianRational
import NativeDatumGaussianQuotient

/-! An exact extension of the old quarter-turn action quotient. The integer
quotient embeds faithfully, and every constructed Gaussian rational is a finite
expression in its elements and the explicitly proved reciprocal operation.
This proves generation of this extension, not that full CH²/CP² selects it. -/
set_option maxHeartbeats 0
namespace Concise.NativeGaussianFractionPresentation

def embedInteger (a : NativeDatumGaussianIntegers.Gaussian) : NativeGaussianRational.Scalar := ⟨a.1,a.2⟩

theorem embedInteger_injective (a b : NativeDatumGaussianIntegers.Gaussian)
    (h : embedInteger a = embedInteger b) : a = b := by
  apply Prod.ext
  · exact Rat.intCast_inj.mp (congrArg NativeGaussianRational.Scalar.re h)
  · exact Rat.intCast_inj.mp (congrArg NativeGaussianRational.Scalar.im h)

theorem embedInteger_zero : embedInteger NativeDatumGaussianIntegers.zero = NativeGaussianRational.zero := rfl
theorem embedInteger_one : embedInteger NativeDatumGaussianIntegers.one = NativeGaussianRational.one := rfl
theorem embedInteger_imag : embedInteger NativeDatumGaussianIntegers.imag = NativeGaussianRational.imag := rfl

theorem embedInteger_neg (a : NativeDatumGaussianIntegers.Gaussian) :
    embedInteger (NativeDatumGaussianIntegers.neg a) = NativeGaussianRational.neg (embedInteger a) := by
  apply NativeGaussianRational.Scalar.ext <;> simp [embedInteger,NativeDatumGaussianIntegers.neg,NativeGaussianRational.neg]

theorem embedInteger_add (a b : NativeDatumGaussianIntegers.Gaussian) :
    embedInteger (NativeDatumGaussianIntegers.add a b) = NativeGaussianRational.add (embedInteger a) (embedInteger b) := by
  apply NativeGaussianRational.Scalar.ext <;> simp [embedInteger,NativeDatumGaussianIntegers.add,NativeGaussianRational.add]

theorem embedInteger_mul (a b : NativeDatumGaussianIntegers.Gaussian) :
    embedInteger (NativeDatumGaussianIntegers.mul a b) = NativeGaussianRational.mul (embedInteger a) (embedInteger b) := by
  apply NativeGaussianRational.Scalar.ext <;> simp [embedInteger,NativeDatumGaussianIntegers.mul,NativeGaussianRational.mul]

theorem embedInteger_star (a : NativeDatumGaussianIntegers.Gaussian) :
    embedInteger (NativeDatumGaussianIntegers.star a) = NativeGaussianRational.star (embedInteger a) := by
  apply NativeGaussianRational.Scalar.ext <;> simp [embedInteger,NativeDatumGaussianIntegers.star,NativeGaussianRational.star]

def embed (a : NativeDatumGaussianQuotient.Scalar) : NativeGaussianRational.Scalar := embedInteger (NativeDatumGaussianQuotient.coefficients a)

theorem embed_injective (a b : NativeDatumGaussianQuotient.Scalar) (h : embed a = embed b) : a = b :=
  NativeDatumGaussianQuotient.coefficients_injective a b (embedInteger_injective _ _ h)

theorem embed_zero : embed (NativeJointOperatorScalarsQuotient.zero NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn) = NativeGaussianRational.zero := rfl
theorem embed_one : embed (NativeJointOperatorScalarsQuotient.one NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn) = NativeGaussianRational.one := rfl
theorem embed_imag : embed (NativeJointOperatorScalarsQuotient.imag NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn) = NativeGaussianRational.imag := rfl

theorem embed_neg (a : NativeDatumGaussianQuotient.Scalar) : embed (NativeJointOperatorScalarsQuotient.neg NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a) = NativeGaussianRational.neg (embed a) := by
  unfold embed; rw [NativeDatumGaussianQuotient.coefficients_neg,embedInteger_neg]

theorem embed_add (a b : NativeDatumGaussianQuotient.Scalar) :
    embed (NativeJointOperatorScalarsQuotient.add NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a b) = NativeGaussianRational.add (embed a) (embed b) := by
  unfold embed; rw [NativeDatumGaussianQuotient.coefficients_add,embedInteger_add]

theorem embed_mul (a b : NativeDatumGaussianQuotient.Scalar) :
    embed (NativeJointOperatorScalarsQuotient.mul NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn a b) = NativeGaussianRational.mul (embed a) (embed b) := by
  unfold embed; rw [NativeDatumGaussianQuotient.coefficients_mul,embedInteger_mul]

theorem embed_star (a : NativeDatumGaussianQuotient.Scalar) :
    embed (NativeJointOperatorReflectionQuotient.star NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn NativeDatumGaussianIntegers.reflection a) =
      NativeGaussianRational.star (embed a) := by
  unfold embed; rw [NativeDatumGaussianQuotient.coefficients_star,embedInteger_star]

theorem ofRat_mul (a b : Rat) : NativeGaussianRational.ofRat (a*b) = NativeGaussianRational.mul (NativeGaussianRational.ofRat a) (NativeGaussianRational.ofRat b) := by
  apply NativeGaussianRational.Scalar.ext <;> simp [NativeGaussianRational.ofRat,NativeGaussianRational.mul,Rat.sub_zero,Rat.add_zero]

theorem ofRat_inv (a : Rat) : NativeGaussianRational.ofRat a⁻¹ = NativeGaussianRational.inv (NativeGaussianRational.ofRat a) := by
  by_cases h : a = 0
  · subst a; change NativeGaussianRational.ofRat (0 : Rat)⁻¹ = NativeGaussianRational.inv NativeGaussianRational.zero
    rw [NativeGaussianRational.inv_zero,Rat.inv_zero]; rfl
  · apply NativeGaussianRational.inverse_unique
    rw [← ofRat_mul,Rat.mul_inv_cancel a h]
    rfl

theorem numerator_denominator (a : Rat) :
    (a.num : Rat) * (a.den : Rat)⁻¹ = a := by
  have h := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div,Rat.div_def] at h
  exact h

/-- The only scalar leaves are elements of the old action quotient. -/
inductive Expression where
  | integer : NativeDatumGaussianQuotient.Scalar → Expression
  | add : Expression → Expression → Expression
  | mul : Expression → Expression → Expression
  | inverse : Expression → Expression

def evaluate : Expression → NativeGaussianRational.Scalar
  | .integer a => embed a
  | .add a b => NativeGaussianRational.add (evaluate a) (evaluate b)
  | .mul a b => NativeGaussianRational.mul (evaluate a) (evaluate b)
  | .inverse a => NativeGaussianRational.inv (evaluate a)

def rationalExpression (a : Rat) : Expression :=
  .mul (.integer (NativeDatumGaussianQuotient.fromCoefficients (a.num,0)))
    (.inverse (.integer (NativeDatumGaussianQuotient.fromCoefficients (a.den,0))))

theorem evaluate_rationalExpression (a : Rat) :
    evaluate (rationalExpression a) = NativeGaussianRational.ofRat a := by
  simp only [rationalExpression,evaluate,embed,NativeDatumGaussianQuotient.coefficients_fromCoefficients]
  change NativeGaussianRational.mul (NativeGaussianRational.ofRat (a.num : Rat)) (NativeGaussianRational.inv (NativeGaussianRational.ofRat (a.den : Rat))) = _
  rw [← ofRat_inv,← ofRat_mul,numerator_denominator]

theorem rational_denominator_nonzero (a : Rat) :
    embed (NativeDatumGaussianQuotient.fromCoefficients (a.den,0)) ≠ NativeGaussianRational.zero := by
  intro h
  have hr := congrArg NativeGaussianRational.Scalar.re h
  simp only [embed,NativeDatumGaussianQuotient.coefficients_fromCoefficients,embedInteger,NativeGaussianRational.zero] at hr
  exact a.den_nz (Rat.natCast_eq_zero_iff.mp hr)

def quote (a : NativeGaussianRational.Scalar) : Expression :=
  .add (rationalExpression a.re)
    (.mul (.integer (NativeJointOperatorScalarsQuotient.imag NativeDatumGaussianIntegers.pointGroup NativeDatumGaussianIntegers.quarterTurn)) (rationalExpression a.im))

theorem evaluate_quote (a : NativeGaussianRational.Scalar) : evaluate (quote a) = a := by
  simp only [quote,evaluate,evaluate_rationalExpression,embed_imag]
  apply NativeGaussianRational.Scalar.ext <;> simp [NativeGaussianRational.ofRat,NativeGaussianRational.imag,NativeGaussianRational.mul,NativeGaussianRational.add,Rat.sub_zero,Rat.add_zero,Rat.zero_add]

theorem every_scalar_generated (a : NativeGaussianRational.Scalar) : ∃ e, evaluate e = a :=
  ⟨quote a,evaluate_quote a⟩

/-- Minimal closure statement for the explicitly constructed extension. -/
theorem generated_induction (P : NativeGaussianRational.Scalar → Prop)
    (hi : ∀ a : NativeDatumGaussianQuotient.Scalar, P (embed a))
    (ha : ∀ a b, P a → P b → P (NativeGaussianRational.add a b))
    (hm : ∀ a b, P a → P b → P (NativeGaussianRational.mul a b))
    (hv : ∀ a, P a → P (NativeGaussianRational.inv a)) (a : NativeGaussianRational.Scalar) : P a := by
  rw [← evaluate_quote a]
  generalize quote a = e
  induction e with
  | integer x => exact hi x
  | add x y hx hy => exact ha _ _ hx hy
  | mul x y hx hy => exact hm _ _ hx hy
  | inverse x hx => exact hv _ hx

end Concise.NativeGaussianFractionPresentation
