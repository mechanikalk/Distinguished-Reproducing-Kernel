import ReturnTransverseLabField

/-! The additive identities are adapted from ClaudeField. We keep both
orders in every product and reverse them explicitly under adjoint. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.TransverseLab
variable {F : Type} [Skew F]

scoped instance : Add F := ⟨Skew.add⟩
scoped instance : Mul F := ⟨Skew.mul⟩
scoped instance : Neg F := ⟨Skew.neg⟩
scoped notation "𝟬" => Skew.zero
scoped notation "𝟭" => Skew.one
scoped postfix:max "⁎" => Skew.conj

theorem addA (a b c : F) : a + b + c = a + (b + c) := Skew.add_assoc a b c
theorem addC (a b : F) : a + b = b + a := Skew.add_comm a b
theorem add0 (a : F) : a + 𝟬 = a := Skew.add_zero a
theorem addN (a : F) : a + -a = 𝟬 := Skew.add_neg a
theorem mulA (a b c : F) : a * b * c = a * (b * c) := Skew.mul_assoc a b c
theorem mul1 (a : F) : a * 𝟭 = a := Skew.mul_one a
theorem mulD (a b c : F) : a * (b + c) = a * b + a * c := Skew.mul_add a b c
theorem mulI {a : F} (h : a ≠ 𝟬) : a * Skew.inv a = 𝟭 := Skew.mul_inv a h
theorem cjA (a b : F) : (a + b)⁎ = a⁎ + b⁎ := Skew.conj_add a b
theorem cjM (a b : F) : (a * b)⁎ = b⁎ * a⁎ := Skew.conj_mul a b
theorem cjJ (a : F) : a⁎⁎ = a := Skew.conj_conj a

theorem zero_add (a : F) : 𝟬 + a = a := (addC _ _).trans (add0 a)
theorem neg_add (a : F) : -a + a = 𝟬 := (addC _ _).trans (addN a)
theorem one_mul (a : F) : 𝟭 * a = a := Skew.one_mul a
theorem add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← addA, addC a b, addA]
theorem add_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have k : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← addA, ← addA, neg_add, zero_add, zero_add] at k
  exact k
theorem add_mul (a b c : F) : (a + b) * c = a * c + b * c := Skew.add_mul a b c
theorem mul_zero (a : F) : a * 𝟬 = 𝟬 := by
  have k : a * 𝟬 + a * 𝟬 = a * 𝟬 + 𝟬 := by rw [← mulD, add0, add0]
  exact add_cancel k
theorem zero_mul (a : F) : 𝟬 * a = 𝟬 := by
  have k : 𝟬 * a + 𝟬 * a = 𝟬 * a + 𝟬 := by rw [← add_mul, add0, add0]
  exact add_cancel k
theorem neg_unique {a b : F} (h : a + b = 𝟬) : b = -a :=
  add_cancel (h.trans (addN a).symm)
theorem neg_neg (a : F) : - -a = a := (neg_unique (neg_add a)).symm
theorem neg_zero : -(𝟬 : F) = 𝟬 := (neg_unique (add0 (𝟬 : F))).symm
theorem neg_mul (a b : F) : -a * b = -(a * b) :=
  neg_unique (by rw [← add_mul, addN, zero_mul])
theorem mul_neg (a b : F) : a * -b = -(a * b) :=
  neg_unique (by rw [← mulD, addN, mul_zero])
theorem neg_add_distrib (a b : F) : -(a + b) = -a + -b :=
  (neg_unique (by rw [addA, add_left_comm b, addN, add0, addN])).symm
theorem cj0 : (𝟬 : F)⁎ = 𝟬 := by
  have k : (𝟬 : F)⁎ + 𝟬⁎ = 𝟬⁎ + 𝟬 := by rw [← cjA, add0, add0]
  exact add_cancel k
theorem cjN (a : F) : (-a)⁎ = -a⁎ :=
  neg_unique (by rw [← cjA, addN, cj0])
theorem cj1 : (𝟭 : F)⁎ = 𝟭 := by
  have k : (𝟭 : F)⁎⁎ = (𝟭⁎ * 𝟭)⁎ := by rw [mul1]
  rw [cjM, cjJ, mul1] at k
  exact k.symm


theorem invM {a : F} (h : a ≠ 𝟬) : Skew.inv a * a = 𝟭 := Skew.inv_mul a h
theorem neg_inj {a b : F} (p : -a = -b) : a = b := by
  have k := congrArg (fun t : F => -t) p
  change - -a = - -b at k
  rw [neg_neg, neg_neg] at k
  exact k

theorem minus_live : (-𝟭 : F) ≠ 𝟬 :=
  fun p => Skew.one_ne_zero (neg_inj (p.trans neg_zero.symm))

theorem cj_live {a : F} (h : a ≠ 𝟬) : a⁎ ≠ 𝟬 := by
  intro c
  exact h (by rw [← cjJ a,c,cj0])

theorem inv_live {a : F} (h : a ≠ 𝟬) : Skew.inv a ≠ 𝟬 := by
  intro c
  have k := mulI h
  rw [c,mul_zero] at k
  exact Skew.one_ne_zero k.symm

theorem solve {a : F} (h : a ≠ 𝟬) (b : F) : ∃ t, a*t = b :=
  ⟨Skew.inv a * b,by rw [← mulA,mulI h,one_mul]⟩

theorem mul_cancel {a b c : F} (h : a ≠ 𝟬) (k : a*b=a*c) : b=c := by
  have r : Skew.inv a*(a*b)=Skew.inv a*(a*c) := congrArg _ k
  rw [← mulA,← mulA,invM h,one_mul,one_mul] at r
  exact r

theorem cancel_right {a b c : F} (h : a ≠ 𝟬) (k : b*a=c*a) : b=c := by
  have r : (b*a)*Skew.inv a=(c*a)*Skew.inv a := congrArg (fun z => z*Skew.inv a) k
  rw [mulA,mulA,mulI h,mul1,mul1] at r
  exact r

theorem medial (a b c d : F) : a+b+(c+d)=a+c+(b+d) := by
  rw [addA,add_left_comm b,← addA]

theorem add_solve (a b : F) : ∃ c, a+c=b :=
  ⟨-a+b,by rw [← addA,addN,zero_add]⟩
end Concise.TransverseLab
