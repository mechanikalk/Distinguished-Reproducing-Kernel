import NativeCompanionRationalAction

/-! The inverse closure of actual native companion operators. Its elements
are equivalence classes of finite operator expressions, identified by their
action on points. The readout is proved bijective with the constructed field;
field inverse laws are consequences of the faithful action, not hypotheses. -/
set_option maxHeartbeats 0
namespace Concise.NativeCompanionOperatorField
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point)
open NativeJointOperatorScalarsCore

inductive Expression where
  | word : ScalarWord → Expression
  | add : Expression → Expression → Expression
  | mul : Expression → Expression → Expression
  | inverse : Expression → Expression

def value : Expression → Scalar
  | .word w => NativeGaussianFractionPresentation.embedInteger (NativeDatumGaussianIntegers.coefficients w)
  | .add a b => NativeGaussianRational.add (value a) (value b)
  | .mul a b => NativeGaussianRational.mul (value a) (value b)
  | .inverse a => NativeGaussianRational.inv (value a)

def action : Expression → Point → Point
  | .word w => ScalarWord.act NativeDatumPointGeometry.pointGroup NativeDatumPointGeometry.quarterTurn w
  | .add a b => fun x => NativeDatumPointGeometry.pointAdd (action a x) (action b x)
  | .mul a b => fun x => action a (action b x)
  | .inverse a => NativeCompanionRationalAction.act (NativeGaussianRational.inv (value a))

theorem action_value (e : Expression) (x : Point) :
    action e x = NativeCompanionRationalAction.act (value e) x := by
  induction e generalizing x with
  | word w => exact NativeCompanionRationalAction.word_action w x
  | add a b ha hb =>
    change NativeDatumPointGeometry.pointAdd (action a x) (action b x) = _
    rw [ha,hb,← NativeCompanionRationalAction.act_add]; rfl
  | mul a b ha hb =>
    change action a (action b x) = _
    rw [ha,hb,← NativeCompanionRationalAction.act_mul]; rfl
  | inverse a => rfl

def translate : NativeGaussianFractionPresentation.Expression → Expression
  | .integer a => .word (NativeDatumGaussianIntegers.quote (NativeDatumGaussianQuotient.coefficients a))
  | .add a b => .add (translate a) (translate b)
  | .mul a b => .mul (translate a) (translate b)
  | .inverse a => .inverse (translate a)

theorem value_translate (e : NativeGaussianFractionPresentation.Expression) :
    value (translate e) = NativeGaussianFractionPresentation.evaluate e := by
  induction e with
  | integer a =>
    change NativeGaussianFractionPresentation.embedInteger
      (NativeDatumGaussianIntegers.coefficients (NativeDatumGaussianIntegers.quote _)) = _
    rw [NativeDatumGaussianIntegers.coefficients_quote]; rfl
  | add a b ha hb => exact congrArgTwo NativeGaussianRational.add ha hb
  | mul a b ha hb => exact congrArgTwo NativeGaussianRational.mul ha hb
  | inverse a ha => exact congrArg NativeGaussianRational.inv ha

def quote (a : Scalar) : Expression := translate (NativeGaussianFractionPresentation.quote a)

theorem value_quote (a : Scalar) : value (quote a) = a :=
  (value_translate _).trans (NativeGaussianFractionPresentation.evaluate_quote a)

def Equivalent (a b : Expression) : Prop := ∀ x, action a x = action b x

theorem equivalent_iff_value (a b : Expression) : Equivalent a b ↔ value a = value b := by
  constructor
  · intro h
    apply NativeCompanionRationalAction.faithful
    intro x
    simpa only [action_value] using h x
  · intro h x
    rw [action_value,action_value,h]

def actionSetoid : Setoid Expression where
  r := Equivalent
  iseqv := ⟨fun _ _ => rfl,
    fun {_ _} h x => (h x).symm,
    fun {_ _ _} h k x => (h x).trans (k x)⟩

def Operator := Quotient actionSetoid
def ofExpression (e : Expression) : Operator := Quotient.mk _ e
def readout : Operator → Scalar := Quotient.lift value (fun a b h => (equivalent_iff_value a b).mp h)
def ofScalar (a : Scalar) : Operator := ofExpression (quote a)

theorem readout_ofExpression (e : Expression) : readout (ofExpression e) = value e := rfl
theorem readout_ofScalar (a : Scalar) : readout (ofScalar a) = a := value_quote a

theorem ofScalar_readout (a : Operator) : ofScalar (readout a) = a := by
  induction a using Quotient.inductionOn with
  | h e => exact Quotient.sound ((equivalent_iff_value _ _).mpr (value_quote _))

theorem readout_injective (a b : Operator) (h : readout a = readout b) : a = b :=
  (ofScalar_readout a).symm.trans ((congrArg ofScalar h).trans (ofScalar_readout b))

def act (a : Operator) (x : Point) : Point :=
  Quotient.lift (s := actionSetoid) (fun e => action e x) (fun _ _ h => h x) a

theorem act_readout (a : Operator) (x : Point) :
    act a x = NativeCompanionRationalAction.act (readout a) x := by
  induction a using Quotient.inductionOn with
  | h e => exact action_value e x

def zero : Operator := ofScalar NativeGaussianRational.zero
def one : Operator := ofScalar NativeGaussianRational.one
def imag : Operator := ofScalar NativeGaussianRational.imag
def add (a b : Operator) : Operator := ofScalar (NativeGaussianRational.add (readout a) (readout b))
def mul (a b : Operator) : Operator := ofScalar (NativeGaussianRational.mul (readout a) (readout b))
def inv (a : Operator) : Operator := ofScalar (NativeGaussianRational.inv (readout a))
def star (a : Operator) : Operator := ofScalar (NativeGaussianRational.star (readout a))

theorem mul_expression (a b : Expression) :
    mul (ofExpression a) (ofExpression b) = ofExpression (.mul a b) := by
  apply readout_injective
  exact readout_ofScalar _

theorem inv_expression (a : Expression) :
    inv (ofExpression a) = ofExpression (.inverse a) := by
  apply readout_injective
  exact readout_ofScalar _

theorem act_mul (a b : Operator) (x : Point) : act (mul a b) x = act a (act b x) := by
  rw [act_readout,act_readout,act_readout]
  change NativeCompanionRationalAction.act (readout (ofScalar _)) x = _
  rw [readout_ofScalar,NativeCompanionRationalAction.act_mul]

theorem act_imag (x : Point) : act imag x = NativeDatumPointGeometry.quarterTurn.act x := by
  rw [act_readout]
  change NativeCompanionRationalAction.act (readout (ofScalar _)) x = _
  rw [readout_ofScalar,NativeCompanionRationalAction.act_imag]

theorem nontrivial : one ≠ zero := by
  intro h
  have hh := congrArg readout h
  exact NativeGaussianRational.zero_ne_one
    ((readout_ofScalar _).symm.trans (hh.symm.trans (readout_ofScalar _)))

theorem readout_nonzero (a : Operator) (ha : a ≠ zero) : readout a ≠ NativeGaussianRational.zero := by
  intro h
  exact ha (readout_injective a zero (h.trans (readout_ofScalar _).symm))

theorem mul_inv (a : Operator) (ha : a ≠ zero) : mul a (inv a) = one := by
  apply readout_injective
  change readout (ofScalar (NativeGaussianRational.mul _ (readout (ofScalar _)))) = readout (ofScalar _)
  rw [readout_ofScalar,readout_ofScalar,readout_ofScalar,
    NativeGaussianRational.mul_inv_cancel (readout_nonzero a ha)]

theorem inv_mul (a : Operator) (ha : a ≠ zero) : mul (inv a) a = one := by
  apply readout_injective
  change readout (ofScalar (NativeGaussianRational.mul (readout (ofScalar _)) _)) = readout (ofScalar _)
  rw [readout_ofScalar,readout_ofScalar,readout_ofScalar,
    NativeGaussianRational.inv_mul_cancel (readout_nonzero a ha)]

theorem reflection_star (a : Operator) (x : Point) :
    NativeDatumPointGeometry.pointReflect (act a (NativeDatumPointGeometry.pointReflect x)) =
      act (star a) x := by
  rw [act_readout,act_readout]
  change _ = NativeCompanionRationalAction.act (readout (ofScalar _)) x
  rw [readout_ofScalar,NativeCompanionRationalAction.reflection_conjugates]

/-- Any collection of actual point operators closed under addition,
composition, and two-sided inversion contains this whole generated field. -/
theorem least_inverse_closure (P : (Point → Point) → Prop)
    (hw : ∀ w, P (ScalarWord.act NativeDatumPointGeometry.pointGroup NativeDatumPointGeometry.quarterTurn w))
    (ha : ∀ f g, P f → P g → P (fun x => NativeDatumPointGeometry.pointAdd (f x) (g x)))
    (hm : ∀ f g, P f → P g → P (fun x => f (g x)))
    (hi : ∀ f g, P f → (∀ x, f (g x) = x) → (∀ x, g (f x) = x) → P g)
    (a : Scalar) : P (NativeCompanionRationalAction.act a) := by
  apply NativeGaussianFractionPresentation.generated_induction
    (fun a => P (NativeCompanionRationalAction.act a)) ?_ ?_ ?_ ?_ a
  · intro q
    have h := hw (NativeDatumGaussianIntegers.quote (NativeDatumGaussianQuotient.coefficients q))
    have he : ScalarWord.act NativeDatumPointGeometry.pointGroup NativeDatumPointGeometry.quarterTurn
        (NativeDatumGaussianIntegers.quote (NativeDatumGaussianQuotient.coefficients q)) =
        NativeCompanionRationalAction.act (NativeGaussianFractionPresentation.embed q) := by
      funext x
      rw [NativeCompanionRationalAction.word_action,NativeDatumGaussianIntegers.coefficients_quote]
      rfl
    exact he ▸ h
  · intro a b hpa hpb
    have he : NativeCompanionRationalAction.act (NativeGaussianRational.add a b) =
        fun x => NativeDatumPointGeometry.pointAdd (NativeCompanionRationalAction.act a x)
          (NativeCompanionRationalAction.act b x) := funext (NativeCompanionRationalAction.act_add a b)
    exact he ▸ ha _ _ hpa hpb
  · intro a b hpa hpb
    have he : NativeCompanionRationalAction.act (NativeGaussianRational.mul a b) =
        fun x => NativeCompanionRationalAction.act a (NativeCompanionRationalAction.act b x) :=
      funext (NativeCompanionRationalAction.act_mul a b)
    exact he ▸ hm _ _ hpa hpb
  · intro a hpa
    by_cases hz : a = NativeGaussianRational.zero
    · subst a
      rw [NativeGaussianRational.inv_zero]
      have he : ScalarWord.act NativeDatumPointGeometry.pointGroup NativeDatumPointGeometry.quarterTurn .zero =
          NativeCompanionRationalAction.act NativeGaussianRational.zero := by
        funext x
        exact (NativeCompanionRationalAction.act_zero x).symm
      exact he ▸ hw .zero
    · exact hi _ _ hpa (NativeCompanionRationalAction.inverse_right a hz)
        (NativeCompanionRationalAction.inverse_left a hz)

end Concise.NativeCompanionOperatorField
