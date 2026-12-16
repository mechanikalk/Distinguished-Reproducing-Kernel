import NativeJointOperatorReflectionCore

/-! A concrete realization of the quarter-turn polynomial presentation.
Its coefficients are Lean Init integers, not imported Mathlib scalars. All
point/J/K and positive norm laws below are proved, not structure hypotheses.
This supplies a canonical integer normal form for these generated words; it
does not prove that every realization of the full datum is this carrier. -/
namespace Concise.NativeDatumGaussianIntegers
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore

abbrev Gaussian := Int × Int

def zero : Gaussian := (0, 0)
def one : Gaussian := (1, 0)
def imag : Gaussian := (0, 1)
def add (x y : Gaussian) : Gaussian := (x.1 + y.1, x.2 + y.2)
def neg (x : Gaussian) : Gaussian := (-x.1, -x.2)
def mul (x y : Gaussian) : Gaussian :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def star (x : Gaussian) : Gaussian := (x.1, -x.2)
def norm (x : Gaussian) : Int := x.1 * x.1 + x.2 * x.2

def pointGroup : PointGroup Gaussian where
  zero := zero
  add := add
  neg := neg
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  neg_add := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)

def quarterTurn : QuarterTurn pointGroup where
  act := fun x => (-x.2, x.1)
  additive := fun _ _ => Prod.ext Int.neg_add rfl
  square := fun _ => rfl

def reflection : Reflection pointGroup quarterTurn where
  act := star
  additive := fun _ _ => Prod.ext rfl Int.neg_add
  involutive := fun x => Prod.ext rfl (Int.neg_neg x.2)
  anti_commute := fun x => Prod.ext (Int.neg_neg (-x.2)).symm rfl

theorem one_ne_zero : one ≠ zero := by decide

theorem quarterTurn_is_imaginary_multiplication (x : Gaussian) :
    quarterTurn.act x = mul imag x := by simp [quarterTurn, mul, imag]

theorem four_returns (x : Gaussian) :
    quarterTurn.act (quarterTurn.act (quarterTurn.act (quarterTurn.act x))) = x := by
  exact Prod.ext (Int.neg_neg x.1) (Int.neg_neg x.2)

theorem four_distinct_events :
    one ≠ imag ∧ one ≠ neg one ∧ one ≠ neg imag ∧
    imag ≠ neg one ∧ imag ≠ neg imag ∧ neg one ≠ neg imag := by decide

theorem mul_zero (x : Gaussian) : mul x zero = zero := by simp [mul,zero]
theorem zero_mul (x : Gaussian) : mul zero x = zero := by simp [mul,zero]
theorem mul_one (x : Gaussian) : mul x one = x := by simp [mul,one]
theorem one_mul (x : Gaussian) : mul one x = x := by simp [mul,one]
theorem mul_assoc (x y z : Gaussian) : mul (mul x y) z = mul x (mul y z) := by
  apply Prod.ext <;> simp only [mul] <;> grind

theorem mul_comm (x y : Gaussian) : mul x y = mul y x := by
  apply Prod.ext <;> simp only [mul] <;> grind

theorem neg_mul (x y : Gaussian) : mul (neg x) y = neg (mul x y) := by
  apply Prod.ext <;> simp only [mul,neg] <;> grind

theorem add_mul (x y z : Gaussian) : mul (add x y) z = add (mul x z) (mul y z) := by
  apply Prod.ext <;> simp only [mul,add] <;> grind

theorem star_mul_self (x : Gaussian) : mul (star x) x = (norm x, 0) := by
  apply Prod.ext <;> simp only [mul,star,norm] <;> grind

theorem square_nonnegative (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

theorem norm_nonnegative (x : Gaussian) : 0 ≤ norm x :=
  Int.add_nonneg (square_nonnegative x.1) (square_nonnegative x.2)

theorem norm_zero (x : Gaussian) (h : norm x = 0) : x = zero := by
  have ha := square_nonnegative x.1
  have hb := square_nonnegative x.2
  have h1 : x.1 * x.1 = 0 := by unfold norm at h; omega
  have h2 : x.2 * x.2 = 0 := by unfold norm at h; omega
  exact Prod.ext ((Int.mul_eq_zero.mp h1).elim id id) ((Int.mul_eq_zero.mp h2).elim id id)

theorem compact_anisotropy (x y : Gaussian) (h : norm x + norm y = 0) :
    x = zero ∧ y = zero := by
  have hx := norm_nonnegative x
  have hy := norm_nonnegative y
  exact ⟨norm_zero x (by omega),norm_zero y (by omega)⟩

theorem norm_mul (x y : Gaussian) : norm (mul x y) = norm x * norm y := by
  simp only [norm,mul]
  grind

theorem no_zero_divisors (x y : Gaussian) (h : mul x y = zero) : x = zero ∨ y = zero := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul,h]; rfl
  exact (Int.mul_eq_zero.mp hn).elim (fun hx => Or.inl (norm_zero x hx))
    (fun hy => Or.inr (norm_zero y hy))

/-- Exact coefficients of the already existing operator syntax. -/
def coefficients : ScalarWord → Gaussian
  | .zero => zero
  | .one => one
  | .imag => imag
  | .neg a => neg (coefficients a)
  | .add a b => add (coefficients a) (coefficients b)
  | .mul a b => mul (coefficients a) (coefficients b)

theorem word_action (a : ScalarWord) (x : Gaussian) :
    ScalarWord.act pointGroup quarterTurn a x = mul (coefficients a) x := by
  induction a generalizing x with
  | zero => exact (zero_mul x).symm
  | one => exact (one_mul x).symm
  | imag => exact quarterTurn_is_imaginary_multiplication x
  | neg a ih =>
    change neg (ScalarWord.act pointGroup quarterTurn a x) = mul (neg (coefficients a)) x
    rw [ih,neg_mul]
  | add a b ha hb =>
    change add (ScalarWord.act pointGroup quarterTurn a x) (ScalarWord.act pointGroup quarterTurn b x) = mul (add (coefficients a) (coefficients b)) x
    rw [ha,hb,add_mul]
  | mul a b ha hb =>
    change ScalarWord.act pointGroup quarterTurn a (ScalarWord.act pointGroup quarterTurn b x) = mul (mul (coefficients a) (coefficients b)) x
    rw [ha,hb,mul_assoc]

theorem coefficients_of_action (a : ScalarWord) :
    ScalarWord.act pointGroup quarterTurn a one = coefficients a :=
  (word_action a one).trans (mul_one _)

theorem equivalent_iff_coefficients (a b : ScalarWord) :
    ScalarWord.Equivalent pointGroup quarterTurn a b ↔ coefficients a = coefficients b := by
  constructor
  · intro h
    exact (coefficients_of_action a).symm.trans ((h one).trans (coefficients_of_action b))
  · intro h x
    rw [word_action,word_action,h]

theorem coefficients_conjugate (a : ScalarWord) :
    coefficients (conjugate a) = star (coefficients a) := by
  have h := conjugate_action pointGroup quarterTurn reflection a one
  have hone : reflection.act one = one := Prod.ext rfl Int.neg_zero
  rw [hone] at h
  change ScalarWord.act pointGroup quarterTurn (conjugate a) one = star (ScalarWord.act pointGroup quarterTurn a one) at h
  simpa only [coefficients_of_action] using h

def naturalWord : Nat → ScalarWord
  | 0 => .zero
  | n+1 => .add (naturalWord n) .one

def integerWord : Int → ScalarWord
  | .ofNat n => naturalWord n
  | .negSucc n => .neg (naturalWord (n+1))

def quote (x : Gaussian) : ScalarWord :=
  .add (integerWord x.1) (.mul (integerWord x.2) .imag)

theorem coefficients_naturalWord (n : Nat) : coefficients (naturalWord n) = (Int.ofNat n,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [naturalWord,coefficients,ih,add,one,Int.natCast_add]

theorem coefficients_integerWord (n : Int) : coefficients (integerWord n) = (n,0) := by
  cases n with
  | ofNat n => exact coefficients_naturalWord n
  | negSucc n => simp [integerWord,coefficients,coefficients_naturalWord,neg,Int.negSucc_eq]

theorem coefficients_quote (x : Gaussian) : coefficients (quote x) = x := by
  simp [quote,coefficients,coefficients_integerWord,mul,imag,add]

theorem normal_form (a : ScalarWord) :
    ScalarWord.Equivalent pointGroup quarterTurn a (quote (coefficients a)) :=
  (equivalent_iff_coefficients _ _).mpr (coefficients_quote _).symm

/-- This presentation is an integer ring, not a field or rational completion. -/
theorem two_has_no_inverse (x : Gaussian) : mul (2,0) x ≠ one := by
  intro h
  have he := congrArg Prod.fst h
  change 2 * x.1 - 0 * x.2 = 1 at he
  omega

end Concise.NativeDatumGaussianIntegers
