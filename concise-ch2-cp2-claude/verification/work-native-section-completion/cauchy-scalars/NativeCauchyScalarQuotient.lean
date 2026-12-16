import NativeCauchyScalarOperations

/-! The concrete quotient carrier of Gaussian-rational Cauchy sequences.
Addition, multiplication, negation and conjugation descend through the proved
equivalence. Their ring/star laws are conclusions. Completeness and field
inversion are not asserted by this module. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalars
open NativeGaussianRational (Scalar)

structure Sequence where
  values : Seq
  cauchy : Cauchy values

def sequenceConstant (a : Scalar) : Sequence := ⟨constant a,constant_cauchy a⟩
def sequenceAdd (a b : Sequence) : Sequence := ⟨fun n => a.values n+b.values n,cauchy_add a.cauchy b.cauchy⟩
def sequenceNeg (a : Sequence) : Sequence := ⟨fun n => -a.values n,cauchy_neg a.cauchy⟩
def sequenceMul (a b : Sequence) : Sequence := ⟨fun n => a.values n*b.values n,cauchy_mul a.cauchy b.cauchy⟩
def sequenceStar (a : Sequence) : Sequence := ⟨fun n => NativeGaussianRational.star (a.values n),cauchy_star a.cauchy⟩

def sequenceSetoid : Setoid Sequence where
  r a b := Equivalent a.values b.values
  iseqv := ⟨fun a => equivalent_refl a.values,fun h => equivalent_symm h,fun h k => equivalent_trans h k⟩

def CompletedScalar := Quotient sequenceSetoid

def ofSequence (a : Sequence) : CompletedScalar := Quotient.mk _ a

theorem ofSequence_eq_iff (a b : Sequence) : ofSequence a=ofSequence b ↔ Equivalent a.values b.values :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s := sequenceSetoid) h⟩

theorem ofSequence_eq_of_values_eq (a b : Sequence) (h : a.values=b.values) : ofSequence a=ofSequence b :=
  (ofSequence_eq_iff a b).mpr (equivalent_of_equal h)

def embed (a : Scalar) : CompletedScalar := ofSequence (sequenceConstant a)
def zero : CompletedScalar := embed 0
def one : CompletedScalar := embed 1
def imag : CompletedScalar := embed NativeGaussianRational.imag

def add : CompletedScalar → CompletedScalar → CompletedScalar :=
  Quotient.lift₂ (fun a b => ofSequence (sequenceAdd a b))
    (fun _ _ _ _ hac hbd => Quotient.sound (equivalent_add hac hbd))

def neg : CompletedScalar → CompletedScalar :=
  Quotient.lift (fun a => ofSequence (sequenceNeg a))
    (fun _ _ h => Quotient.sound (equivalent_neg h))

def mul : CompletedScalar → CompletedScalar → CompletedScalar :=
  Quotient.lift₂ (fun a b => ofSequence (sequenceMul a b))
    (fun a _ _ d hac hbd => Quotient.sound (equivalent_mul a.cauchy d.cauchy hac hbd))

def star : CompletedScalar → CompletedScalar :=
  Quotient.lift (fun a => ofSequence (sequenceStar a))
    (fun _ _ h => Quotient.sound (equivalent_star h))

theorem add_ofSequence (a b : Sequence) : add (ofSequence a) (ofSequence b)=ofSequence (sequenceAdd a b) := rfl
theorem neg_ofSequence (a : Sequence) : neg (ofSequence a)=ofSequence (sequenceNeg a) := rfl
theorem mul_ofSequence (a b : Sequence) : mul (ofSequence a) (ofSequence b)=ofSequence (sequenceMul a b) := rfl
theorem star_ofSequence (a : Sequence) : star (ofSequence a)=ofSequence (sequenceStar a) := rfl

theorem embed_add (a b : Scalar) : embed (a+b)=add (embed a) (embed b) := rfl
theorem embed_neg (a : Scalar) : embed (-a)=neg (embed a) := rfl
theorem embed_mul (a b : Scalar) : embed (a*b)=mul (embed a) (embed b) := rfl
theorem embed_star (a : Scalar) : embed (NativeGaussianRational.star a)=star (embed a) := rfl

theorem embed_injective {a b : Scalar} (h : embed a=embed b) : a=b :=
  (constant_equivalent_iff a b).mp ((ofSequence_eq_iff _ _).mp h)

theorem zero_ne_one : zero ≠ one := fun h => NativeGaussianRational.zero_ne_one (embed_injective h)

theorem add_assoc (a b c : CompletedScalar) : add (add a b) c=add a (add b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply ofSequence_eq_of_values_eq
  funext n
  change (a.values n+b.values n)+c.values n=a.values n+(b.values n+c.values n)
  grind

theorem add_comm (a b : CompletedScalar) : add a b=add b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  change a.values n+b.values n=b.values n+a.values n
  grind

theorem zero_add (a : CompletedScalar) : add zero a=a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  change 0+a.values n=a.values n
  grind

theorem add_zero (a : CompletedScalar) : add a zero=a := by rw [add_comm,zero_add]

theorem neg_add (a : CompletedScalar) : add (neg a) a=zero := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  change -a.values n+a.values n=0
  grind

theorem mul_assoc (a b c : CompletedScalar) : mul (mul a b) c=mul a (mul b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply ofSequence_eq_of_values_eq
  funext n
  change (a.values n*b.values n)*c.values n=a.values n*(b.values n*c.values n)
  grind

theorem mul_comm (a b : CompletedScalar) : mul a b=mul b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  change a.values n*b.values n=b.values n*a.values n
  grind

theorem one_mul (a : CompletedScalar) : mul one a=a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  change 1*a.values n=a.values n
  grind

theorem mul_one (a : CompletedScalar) : mul a one=a := by rw [mul_comm,one_mul]

theorem zero_mul (a : CompletedScalar) : mul zero a=zero := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  change 0*a.values n=0
  grind

theorem mul_zero (a : CompletedScalar) : mul a zero=zero := by rw [mul_comm,zero_mul]

theorem mul_add (a b c : CompletedScalar) : mul a (add b c)=add (mul a b) (mul a c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply ofSequence_eq_of_values_eq
  funext n
  change a.values n*(b.values n+c.values n)=a.values n*b.values n+a.values n*c.values n
  grind

theorem add_mul (a b c : CompletedScalar) : mul (add a b) c=add (mul a c) (mul b c) := by
  rw [mul_comm,mul_add,mul_comm c a,mul_comm c b]

theorem star_zero : star zero=zero := by
  exact congrArg embed NativeGaussianRational.star_zero

theorem star_one : star one=one := by
  exact congrArg embed NativeGaussianRational.star_one

theorem star_add (a b : CompletedScalar) : star (add a b)=add (star a) (star b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeGaussianRational.star_add (a.values n) (b.values n)

theorem star_mul (a b : CompletedScalar) : star (mul a b)=mul (star a) (star b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeGaussianRational.star_mul (a.values n) (b.values n)

theorem star_neg (a : CompletedScalar) : star (neg a)=neg (star a) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeGaussianRational.star_neg (a.values n)

theorem star_involutive (a : CompletedScalar) : star (star a)=a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeGaussianRational.star_involutive (a.values n)

theorem imag_square : mul imag imag=neg one := congrArg embed NativeGaussianRational.imag_square

theorem star_imag : star imag=neg imag := congrArg embed NativeGaussianRational.star_imag

end Concise.NativeCauchyScalars
