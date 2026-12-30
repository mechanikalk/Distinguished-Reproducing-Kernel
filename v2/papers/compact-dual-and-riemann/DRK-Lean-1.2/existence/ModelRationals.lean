import ModelBase

/-! Represent rational numbers by least codes and decide which are squares. -/

set_option autoImplicit false
set_option genInjectivity false

/- Construct canonical representatives from codes and a computable equivalence.
   No quotient operation, choice function or normalization of fractions is required. -/
namespace Concise.FieldModel.Codes

def search (P : Nat → Prop) (d : ∀ i, Decidable (P i)) :
    (n : Nat) → {k // P k ∧ ∀ j, P j → k ≤ j} ⊕ PLift (∀ j, j < n → ¬ P j)
  | 0 => .inr ⟨fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | n+1 =>
    match search P d n with
    | .inl w => .inl w
    | .inr no =>
      match d n with
      | .isTrue hn => .inl ⟨n,hn,fun j hj => Nat.le_of_not_lt (fun h => no.down j h hj)⟩
      | .isFalse hn => .inr ⟨fun j hj p =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
            (fun lt => no.down j lt p) (fun eq => hn (eq ▸ p))⟩

variable (R : Nat → Nat → Prop) (d : ∀ i j, Decidable (R i j))
variable (refl : ∀ i, R i i)

def least (i : Nat) : {k // R i k ∧ ∀ j, R i j → k ≤ j} :=
  match search (R i) (d i) (i+1) with
  | .inl w => w
  | .inr no => False.elim (no.down i (Nat.lt_succ_self i) (refl i))

variable (sym : ∀ i j, R i j → R j i)
variable (tr : ∀ i j k, R i j → R j k → R i k)

include sym tr in
theorem same_code (i j : Nat) :
    (least R d refl i).val = (least R d refl j).val ↔ R i j := by
  obtain ⟨a,ia,ma⟩ := least R d refl i
  obtain ⟨b,jb,mb⟩ := least R d refl j
  constructor
  · intro h
    change a = b at h
    exact tr i b j (h ▸ ia) (sym j b jb)
  intro h
  exact Nat.le_antisymm (ma b (tr i j b h jb)) (mb a (tr j i a (sym i j h) ia))

include sym tr in
theorem stable (i : Nat) :
    (least R d refl (least R d refl i).val).val = (least R d refl i).val :=
  (same_code R d refl sym tr _ _).mpr (sym _ _ (least R d refl i).property.1)

def Rep := {i : Nat // (least R d refl i).val = i}

def normalize (sym : ∀ i j, R i j → R j i) (tr : ∀ i j k, R i j → R j k → R i k)
    (i : Nat) : Rep R d refl :=
  ⟨(least R d refl i).val, stable R d refl sym tr i⟩

theorem normalize_eq (i j : Nat) :
    normalize R d refl sym tr i = normalize R d refl sym tr j ↔ R i j := by
  have h := same_code R d refl sym tr i j
  exact ⟨fun eq => h.mp (congrArg Subtype.val eq),fun r => Subtype.ext (h.mpr r)⟩

theorem normalize_rep (x : Rep R d refl) : normalize R d refl sym tr x.val = x :=
  Subtype.ext x.property

end Concise.FieldModel.Codes

/- A triangular enumeration visits a pair (stage, code) after the stage is available. -/
namespace Concise.FieldModel
open Base

def diag : Nat → Nat
  | 0 => 0
  | n+1 => diag n + n + 1

def pair (i j : Nat) := diag (j+i) + i

def advance : Nat × Nat → Nat × Nat
  | (a,0) => (0,a+1)
  | (a,b+1) => (a+1,b)

def split : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => advance (split n)

theorem walk (n i j : Nat) (h : split n = (0,j+i)) :
    split (n+i) = (i,j) := by
  induction i generalizing j with
  | zero => exact h
  | succ i ih =>
    have t : split n = (0,j+1+i) := h.trans (congrArg (fun a => (0,a)) (Nat.succ_add j i).symm)
    exact congrArg advance (ih (j+1) t)

theorem split_diag (n : Nat) : split (diag n) = (0,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := walk (diag n) n 0 (ih.trans (congrArg (fun a => (0,a)) (Nat.zero_add n).symm))
    exact congrArg advance t

theorem split_pair (i j : Nat) : split (pair i j) = (i,j) :=
  walk _ i j (split_diag (j+i))

def Listing.nat : Listing Nat := ⟨id,id,fun _ => rfl⟩

def Listing.prod {X Y : Type} (a : Listing X) (b : Listing Y) : Listing (X × Y) where
  encode p := pair (a.encode p.1) (b.encode p.2)
  decode n := (a.decode (split n).1,b.decode (split n).2)
  back := by
    rintro ⟨x,y⟩
    dsimp only
    rw [split_pair]
    dsimp only
    rw [a.back, b.back]

end Concise.FieldModel

/-! Elementary natural arithmetic with explicit axiom-free proofs for the
    rearrangements and cancellations used in signed fractions. -/
namespace Concise.FieldModel.Rational.N

theorem add_mul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem mul_left_comm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem mul_right_comm (a b c : Nat) : a*b*c = a*c*b := by
  rw [mul_assoc, Nat.mul_comm b c, mul_assoc]

theorem add_left_cancel {a b c : Nat} (h : a+b = a+c) : b = c :=
  (Nat.lt_trichotomy b c).elim
    (fun l => (Nat.ne_of_lt (Nat.add_lt_add_left l a) h).elim)
    (fun r => r.elim id (fun l => (Nat.ne_of_lt (Nat.add_lt_add_left l a) h.symm).elim))

theorem add_right_cancel {a b c : Nat} (h : b+a = c+a) : b = c :=
  add_left_cancel ((Nat.add_comm a b).trans (h.trans (Nat.add_comm c a)))

theorem add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b-a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ b => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

theorem sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b-a :=
  Nat.lt_of_add_lt_add_left
    (show a + 0 < a + (b-a) by rw [add_sub_of_le (Nat.le_of_lt h)] ; exact h)

end Concise.FieldModel.Rational.N

/-! A pair represents the formal difference of its two natural components.
    Addition, multiplication and scaling satisfy the semiring laws directly
    on pairs. Only cancellation requires the balance relation. -/
namespace Concise.FieldModel.Rational

structure Diff where
  a : Nat
  b : Nat

namespace Diff

instance : Add Diff := ⟨fun x y => ⟨x.a+y.a, x.b+y.b⟩⟩
instance : Mul Diff := ⟨fun x y => ⟨x.a*y.a+x.b*y.b, x.a*y.b+x.b*y.a⟩⟩
instance : Neg Diff := ⟨fun x => ⟨x.b,x.a⟩⟩

def scale (x : Diff) (d : Nat) : Diff := ⟨x.a*d,x.b*d⟩
def bal (x y : Diff) : Prop := x.a+y.b = x.b+y.a
def nn (x : Diff) : Prop := x.b ≤ x.a
def ofNat (a : Nat) : Diff := ⟨a,0⟩

theorem ext {x y : Diff} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

theorem interchange (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, ← Nat.add_assoc]

theorem addC (x y : Diff) : x+y = y+x :=
  ext (Nat.add_comm _ _) (Nat.add_comm _ _)

theorem addA (x y z : Diff) : x+y+z = x+(y+z) :=
  ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

theorem mulC (x y : Diff) : x*y = y*x := by
  apply ext
  · change x.a*y.a+x.b*y.b = y.a*x.a+y.b*x.b
    rw [Nat.mul_comm x.a, Nat.mul_comm x.b]
  change x.a*y.b+x.b*y.a = y.a*x.b+y.b*x.a
  rw [Nat.mul_comm x.a, Nat.mul_comm x.b, Nat.add_comm]

theorem assoc_component (a b c d e f : Nat) :
    (a*c+b*d)*e + (a*d+b*c)*f = a*(c*e+d*f)+b*(c*f+d*e) := by
  rw [N.add_mul, N.add_mul, N.mul_assoc, N.mul_assoc b, N.mul_assoc a d,
      N.mul_assoc b c, Nat.mul_add a, Nat.mul_add b, interchange, Nat.add_comm (b*(d*e))]

theorem mulA (x y z : Diff) : x*y*z = x*(y*z) :=
  ext (assoc_component x.a x.b y.a y.b z.a z.b)
      (assoc_component x.a x.b y.a y.b z.b z.a)

theorem distrib_component (a b c d e f : Nat) :
    a*(c+e)+b*(d+f) = a*c+b*d+(a*e+b*f) := by
  rw [Nat.mul_add, Nat.mul_add, interchange]

theorem mulD (x y z : Diff) : x*(y+z) = x*y+x*z :=
  ext (distrib_component x.a x.b y.a y.b z.a z.b)
      (distrib_component x.a x.b y.b y.a z.b z.a)

theorem scale_one (x : Diff) : x.scale 1 = x :=
  ext (Nat.mul_one _) (Nat.mul_one _)

theorem scale_zero (d : Nat) : (ofNat 0).scale d = ofNat 0 :=
  ext (Nat.zero_mul _) (Nat.zero_mul _)

theorem mul_one (x : Diff) : x * ofNat 1 = x := by
  apply ext
  · change x.a*1+x.b*0 = x.a
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  change x.a*0+x.b*1 = x.b
  rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]

theorem scale_scale (x : Diff) (m n : Nat) : (x.scale m).scale n = x.scale (m*n) :=
  ext (N.mul_assoc _ _ _) (N.mul_assoc _ _ _)

theorem scale_add (x y : Diff) (n : Nat) : (x+y).scale n = x.scale n+y.scale n :=
  ext (N.add_mul _ _ _) (N.add_mul _ _ _)

theorem scale_mul (x y : Diff) (n : Nat) : (x*y).scale n = x*y.scale n := by
  apply ext
  · change (x.a*y.a+x.b*y.b)*n = x.a*(y.a*n)+x.b*(y.b*n)
    rw [N.add_mul, N.mul_assoc, N.mul_assoc x.b]
  change (x.a*y.b+x.b*y.a)*n = x.a*(y.b*n)+x.b*(y.a*n)
  rw [N.add_mul, N.mul_assoc, N.mul_assoc x.b]

theorem mul_scale (x y : Diff) (n : Nat) : (x*y).scale n = x.scale n*y := by
  rw [mulC, scale_mul, mulC]

theorem scale_both (x y : Diff) (m n : Nat) :
    (x*y).scale (m*n) = x.scale m * y.scale n := by
  rw [← scale_scale, mul_scale x y, scale_mul]

theorem bal_refl (x : Diff) : x.bal x := Nat.add_comm _ _

theorem bal_symm {x y : Diff} (h : x.bal y) : y.bal x :=
  (Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _))

theorem bal_trans {x y z : Diff} (h : x.bal y) (k : y.bal z) : x.bal z := by
  unfold bal at *
  apply N.add_right_cancel (a := y.b)
  rw [Nat.add_right_comm, h, Nat.add_assoc, k, ← Nat.add_assoc, Nat.add_right_comm]

theorem bal_neg {x y : Diff} (h : x.bal y) : (-x).bal (-y) := h.symm

theorem bal_add {x y u v : Diff} (h : x.bal y) (k : u.bal v) :
    (x+u).bal (y+v) :=
  (interchange _ _ _ _).trans ((congr (congrArg Nat.add h) k).trans (interchange _ _ _ _))

theorem bal_scale {x y : Diff} (h : x.bal y) (n : Nat) :
    (x.scale n).bal (y.scale n) :=
  (N.add_mul _ _ _).symm.trans ((congrArg (· * n) h).trans (N.add_mul _ _ _))

theorem cancel_scale {x y : Diff} {n : Nat} (hn : 0 < n)
    (h : (x.scale n).bal (y.scale n)) : x.bal y :=
  Nat.eq_of_mul_eq_mul_right hn ((N.add_mul _ _ _).trans (h.trans (N.add_mul _ _ _).symm))

theorem expansion (x y : Diff) : x*y = x.scale y.a + (-x).scale y.b :=
  ext rfl (Nat.add_comm _ _)

theorem bal_right {x y : Diff} (h : x.bal y) (z : Diff) : (x*z).bal (y*z) := by
  rw [expansion, expansion y]
  exact bal_add (bal_scale h _) (bal_scale (bal_neg h) _)

theorem bal_mul {x y u v : Diff} (h : x.bal y) (k : u.bal v) : (x*u).bal (y*v) := by
  apply bal_trans (bal_right h u)
  rw [mulC y, mulC y]
  exact bal_right k y

theorem nn_of_bal {x y : Diff} (h : x.bal y) (hx : x.nn) : y.nn := by
  apply Nat.le_of_not_lt
  intro lt
  have k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt x.b) (Nat.add_le_add_right hx y.b)
  exact Nat.ne_of_lt k h.symm

theorem nn_scale {x : Diff} (hx : x.nn) (d : Nat) : (x.scale d).nn :=
  Nat.mul_le_mul_right _ hx

theorem nn_of_scale {x : Diff} {d : Nat} (hd : 0 < d) (h : (x.scale d).nn) : x.nn :=
  Nat.le_of_mul_le_mul_right h hd

theorem nn_add {x y : Diff} (hx : x.nn) (hy : y.nn) : (x+y).nn :=
  Nat.add_le_add hx hy

theorem nn_cancel {x y : Diff} (hx : x.nn) (hy : y.nn) (h : (x+y).a = (x+y).b) :
    x.a = x.b := by
  apply Nat.le_antisymm _ hx
  apply Nat.le_of_not_lt
  intro lt
  have k := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt y.b) (Nat.add_le_add_left hy x.a)
  exact Nat.ne_of_lt k h.symm

theorem bal_zero_iff (x : Diff) : x.bal (ofNat 0) ↔ x.a = x.b := ⟨id,id⟩

end Diff

end Concise.FieldModel.Rational

/-! Fractions with a positive denominator and the cross multiplication test. -/
namespace Concise.FieldModel.Rational

structure Raw where
  num : Diff
  den : Nat
  pos : 0 < den

namespace Raw
open Diff

def eqv (x y : Raw) := (x.num.scale y.den).bal (y.num.scale x.den)
def plus (x y : Raw) : Raw :=
  ⟨x.num.scale y.den + y.num.scale x.den, x.den*y.den, Nat.mul_pos x.pos y.pos⟩
def times (x y : Raw) : Raw := ⟨x.num*y.num, x.den*y.den, Nat.mul_pos x.pos y.pos⟩
def opp (x : Raw) : Raw := ⟨-x.num, x.den, x.pos⟩
def zero : Raw := ⟨ofNat 0,1,Nat.zero_lt_one⟩
def one : Raw := ⟨ofNat 1,1,Nat.zero_lt_one⟩

theorem eqv_zero (x : Raw) : eqv x zero ↔ x.num.a = x.num.b := by
  change (x.num.scale 1).bal ((ofNat 0).scale x.den) ↔ _
  rw [scale_one, scale_zero]
  exact bal_zero_iff _

theorem refl (x : Raw) : eqv x x := bal_refl _

theorem symm {x y : Raw} (h : eqv x y) : eqv y x := bal_symm h

theorem trans {x y z : Raw} (h : eqv x y) (k : eqv y z) : eqv x z := by
  have p := bal_scale h z.den
  have q := bal_scale k x.den
  apply cancel_scale y.pos
  rw [scale_scale, scale_scale, Nat.mul_comm y.den] at p
  rw [scale_scale, scale_scale, Nat.mul_comm z.den, Nat.mul_comm y.den] at q
  rw [scale_scale, scale_scale]
  exact bal_trans p q

theorem times_congr {x y u v : Raw} (h : eqv x y) (k : eqv u v) :
    eqv (times x u) (times y v) := by
  change ((x.num*u.num).scale (y.den*v.den)).bal ((y.num*v.num).scale (x.den*u.den))
  rw [scale_both, scale_both]
  exact bal_mul h k

theorem opp_congr {x y : Raw} (h : eqv x y) : eqv (opp x) (opp y) := bal_neg h

end Raw

end Concise.FieldModel.Rational

/-! Congruence, ring laws and order for the cross multiplication relation. -/
namespace Concise.FieldModel.Rational.Raw
open Diff

theorem ext {x y : Raw} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x
  cases y
  cases hn
  cases hd
  rfl

theorem plusC (x y : Raw) : plus x y = plus y x :=
  ext (addC _ _) (Nat.mul_comm _ _)

theorem timesC (x y : Raw) : times x y = times y x :=
  ext (mulC _ _) (Nat.mul_comm _ _)

theorem timesA (x y z : Raw) : times (times x y) z = times x (times y z) :=
  ext (mulA _ _ _) (N.mul_assoc _ _ _)

theorem plusA (x y z : Raw) : plus (plus x y) z = plus x (plus y z) := by
  apply ext _ (N.mul_assoc _ _ _)
  change (x.num.scale y.den + y.num.scale x.den).scale z.den + z.num.scale (x.den*y.den) =
      x.num.scale (y.den*z.den) + (y.num.scale z.den + z.num.scale y.den).scale x.den
  rw [scale_add, scale_add, scale_scale, scale_scale, scale_scale, scale_scale,
      Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den, addA]

theorem plus_zero (x : Raw) : plus x zero = x := by
  apply ext _ (Nat.mul_one _)
  change x.num.scale 1 + (ofNat 0).scale x.den = x.num
  rw [scale_one, scale_zero]
  exact Diff.ext rfl rfl

theorem times_one (x : Raw) : times x one = x :=
  ext (mul_one _) (Nat.mul_one _)

theorem plus_opp (x : Raw) : eqv (plus x (opp x)) zero := by
  apply (eqv_zero _).mpr
  exact Nat.add_comm (x.num.a*x.den) (x.num.b*x.den)

theorem one_ne_zero : ¬ eqv one zero :=
  fun h => Nat.ne_of_lt Nat.zero_lt_one ((eqv_zero _).mp h).symm

theorem plus_right {x y : Raw} (h : eqv x y) (u : Raw) :
    eqv (plus x u) (plus y u) := by
  change ((x.num.scale u.den + u.num.scale x.den).scale (y.den*u.den)).bal
      ((y.num.scale u.den + u.num.scale y.den).scale (x.den*u.den))
  rw [scale_add, scale_add, scale_scale, scale_scale, scale_scale, scale_scale,
      N.mul_left_comm u.den y.den, N.mul_left_comm u.den x.den, N.mul_left_comm x.den y.den]
  have k := bal_scale h (u.den*u.den)
  rw [scale_scale, scale_scale] at k
  exact bal_add k (bal_refl _)

theorem plus_congr {x y u v : Raw} (h : eqv x y) (k : eqv u v) :
    eqv (plus x u) (plus y v) := by
  apply trans (plus_right h u)
  rw [plusC y u, plusC y v]
  exact plus_right k y

theorem scale_eqv {x y : Raw} (n : Nat)
    (hn : y.num = x.num.scale n) (hd : y.den = x.den*n) : eqv x y := by
  unfold eqv
  rw [hn, hd, scale_scale, Nat.mul_comm n]
  exact bal_refl _

theorem times_plus (x y z : Raw) :
    eqv (times x (plus y z)) (plus (times x y) (times x z)) := by
  apply scale_eqv x.den
  · change (x.num*y.num).scale (x.den*z.den) + (x.num*z.num).scale (x.den*y.den) =
        (x.num*(y.num.scale z.den + z.num.scale y.den)).scale x.den
    rw [mulD, scale_add, ← scale_mul, ← scale_mul, scale_scale, scale_scale,
        Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den]
  change x.den*y.den*(x.den*z.den) = x.den*(y.den*z.den)*x.den
  rw [Nat.mul_comm x.den z.den, ← N.mul_assoc, N.mul_assoc x.den y.den z.den]

theorem nn_congr {x y : Raw} (h : eqv x y) (hx : x.num.nn) : y.num.nn :=
  nn_of_scale x.pos (nn_of_bal h (nn_scale hx _))

theorem nn_plus {x y : Raw} (hx : x.num.nn) (hy : y.num.nn) : (plus x y).num.nn :=
  nn_add (nn_scale hx _) (nn_scale hy _)

theorem nn_cancel_plus {x y : Raw} (hx : x.num.nn) (hy : y.num.nn)
    (h : eqv (plus x y) zero) : eqv x zero :=
  (eqv_zero _).mpr (Nat.eq_of_mul_eq_mul_right y.pos
    (nn_cancel (nn_scale hx y.den) (nn_scale hy x.den) ((eqv_zero _).mp h)))

end Concise.FieldModel.Rational.Raw

/-! Compute the sign and reciprocal of a signed fraction before normalization. -/
namespace Concise.FieldModel.Rational.Raw
open Diff

theorem nonnegative_rep (x : Raw) (h : x.num.b ≤ x.num.a) :
    eqv x ⟨⟨x.num.a-x.num.b, 0⟩, x.den, x.pos⟩ := by
  apply bal_scale (y := ⟨x.num.a-x.num.b, 0⟩)
  exact (N.add_sub_of_le h).symm

theorem negative_rep (x : Raw) (h : x.num.a < x.num.b) :
    eqv x ⟨⟨0, x.num.b-x.num.a⟩, x.den, x.pos⟩ := by
  apply bal_scale (y := ⟨0, x.num.b-x.num.a⟩)
  exact N.add_sub_of_le (Nat.le_of_lt h)

def signs (x : Raw) :
    (Σ a : Nat, PLift (eqv x ⟨⟨a,0⟩,x.den,x.pos⟩)) ⊕
    (Σ a : Nat, PLift (0 < a ∧ eqv x ⟨⟨0,a⟩,x.den,x.pos⟩)) :=
  if h : x.num.a < x.num.b then
    .inr ⟨_, ⟨N.sub_pos_of_lt h, negative_rep x h⟩⟩
  else
    .inl ⟨_, ⟨nonnegative_rep x (Nat.le_of_not_lt h)⟩⟩

theorem swapped (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    eqv (times ⟨⟨a,0⟩,d,hd⟩ ⟨⟨d,0⟩,a,ha⟩) one := by
  change ((a*d+0*0)*1)+(0*(d*a)) = ((a*0+0*d)*1)+(1*(d*a))
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem swapped_neg (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    eqv (times ⟨⟨0,a⟩,d,hd⟩ ⟨⟨0,d⟩,a,ha⟩) one := by
  change ((0*0+a*d)*1)+(0*(d*a)) = ((0*d+a*0)*1)+(1*(d*a))
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

def inverse (x : Raw) :
    {y : Raw // (eqv x zero → eqv y zero) ∧ (¬eqv x zero → eqv (times x y) one)} :=
  if h : x.num.a < x.num.b then
    let ha := N.sub_pos_of_lt h
    ⟨⟨⟨0,x.den⟩, _, ha⟩,
      fun z => (Nat.ne_of_lt h ((eqv_zero _).mp z)).elim,
      fun _ => trans (times_congr (negative_rep x h) (refl _)) (swapped_neg _ _ ha x.pos)⟩
  else if k : x.num.b < x.num.a then
    let ha := N.sub_pos_of_lt k
    ⟨⟨⟨x.den,0⟩, _, ha⟩,
      fun z => (Nat.ne_of_lt k ((eqv_zero _).mp z).symm).elim,
      fun _ => trans (times_congr (nonnegative_rep x (Nat.le_of_lt k)) (refl _))
        (swapped _ _ ha x.pos)⟩
  else
    ⟨zero, fun _ => refl _, fun ne =>
      (ne ((eqv_zero x).mpr (Nat.le_antisymm (Nat.le_of_not_lt k) (Nat.le_of_not_lt h)))).elim⟩

def recip (x : Raw) : Raw := (inverse x).val

theorem recip_zero (x : Raw) (h : eqv x zero) : eqv (recip x) zero :=
  (inverse x).property.1 h

theorem times_recip (x : Raw) (h : ¬eqv x zero) : eqv (times x (recip x)) one :=
  (inverse x).property.2 h

end Concise.FieldModel.Rational.Raw

/-! A concrete countable field. The raw fraction (a−b)/d gets the least
    natural code among all triples representing the same value. Thus equality
    on the field is ordinary equality, while the arithmetic proofs can use
    any convenient fraction representatives. -/
namespace Concise.FieldModel.Rational

def triples := Listing.prod (Listing.prod Listing.nat Listing.nat) Listing.nat
def encode (x : Raw) := triples.encode ((x.num.a,x.num.b), x.den.pred)
def ofTriple (t : (Nat × Nat) × Nat) : Raw :=
  ⟨⟨t.1.1,t.1.2⟩,t.2.succ,Nat.zero_lt_succ _⟩

def decode (n : Nat) := ofTriple (triples.decode n)

theorem decode_encode (x : Raw) : decode (encode x) = x := by
  unfold encode decode
  rw [triples.back]
  exact Raw.ext rfl (Nat.succ_pred_eq_of_pos x.pos)

def rel (i j : Nat) := Raw.eqv (decode i) (decode j)
def test (i j : Nat) : Decidable (rel i j) := by
  unfold rel Raw.eqv Diff.bal
  exact Nat.decEq _ _

theorem same (i : Nat) : rel i i := Raw.refl _
theorem rev (i j : Nat) : rel i j → rel j i := Raw.symm
theorem join (i j k : Nat) : rel i j → rel j k → rel i k := Raw.trans

def Q := Codes.Rep rel test same
def listing : Listing Q :=
  ⟨fun x => x.val, Codes.normalize rel test same rev join, Codes.normalize_rep _ _ _ _ _⟩

def decideEq (x y : Q) : Decidable (x = y) :=
  match Nat.decEq (listing.encode x) (listing.encode y) with
  | .isTrue h => .isTrue ((listing.back x).symm.trans
      ((congrArg listing.decode h).trans (listing.back y)))
  | .isFalse h => .isFalse (fun k => h (congrArg listing.encode k))

def pack (x : Raw) : Q := listing.decode (encode x)
def unpack (q : Q) : Raw := decode (listing.encode q)

theorem pack_eq (x y : Raw) : pack x = pack y ↔ Raw.eqv x y := by
  have h := Codes.normalize_eq rel test same rev join (encode x) (encode y)
  unfold rel at h
  rw [decode_encode, decode_encode] at h
  exact h

theorem pack_unpack (q : Q) : pack (unpack q) = q := by
  apply Eq.trans _ (listing.back q)
  apply (Codes.normalize_eq rel test same rev join (encode (unpack q)) (listing.encode q)).mpr
  unfold rel
  rw [decode_encode]
  exact Raw.refl _

theorem unpack_pack (x : Raw) : Raw.eqv (unpack (pack x)) x :=
  (pack_eq _ _).mp (pack_unpack _)

def plus (x y : Q) := pack (Raw.plus (unpack x) (unpack y))
def times (x y : Q) := pack (Raw.times (unpack x) (unpack y))
def neg (x : Q) := pack (Raw.opp (unpack x))
def inv (x : Q) := pack (Raw.recip (unpack x))
def nn (x : Q) := (unpack x).num.nn

theorem plus_pack (x y : Raw) : plus (pack x) (pack y) = pack (Raw.plus x y) :=
  (pack_eq _ _).mpr (Raw.plus_congr (unpack_pack x) (unpack_pack y))

theorem times_pack (x y : Raw) : times (pack x) (pack y) = pack (Raw.times x y) :=
  (pack_eq _ _).mpr (Raw.times_congr (unpack_pack x) (unpack_pack y))

theorem neg_pack (x : Raw) : neg (pack x) = pack (Raw.opp x) :=
  (pack_eq _ _).mpr (Raw.opp_congr (unpack_pack x))

theorem nn_pack (x : Raw) (h : x.num.nn) : nn (pack x) :=
  Raw.nn_congr (Raw.symm (unpack_pack x)) h

def frac (a b d : Nat) (hd : 0 < d) : Q := pack ⟨⟨a,b⟩,d,hd⟩

theorem frac_eq (a b d c e f : Nat) (hd : 0 < d) (hf : 0 < f) :
    frac a b d hd = frac c e f hf ↔ a*f+e*d = b*f+c*d :=
  pack_eq ⟨⟨a,b⟩,d,hd⟩ ⟨⟨c,e⟩,f,hf⟩

def view (q : Q) :
    (Σ a : Nat, Σ d : Nat, PLift (0 < d ∧ ∀ hd : 0 < d, q = frac a 0 d hd)) ⊕
    (Σ a : Nat, Σ d : Nat, PLift (0 < a ∧ 0 < d ∧ ∀ hd : 0 < d, q = frac 0 a d hd)) :=
  match Raw.signs (unpack q) with
  | .inl ⟨a,h⟩ => .inl ⟨a, (unpack q).den, ⟨(unpack q).pos, fun _ =>
      (pack_unpack q).symm.trans ((pack_eq _ _).mpr h.down)⟩⟩
  | .inr ⟨a,h⟩ => .inr ⟨a, (unpack q).den, ⟨h.down.1, (unpack q).pos, fun _ =>
      (pack_unpack q).symm.trans ((pack_eq _ _).mpr h.down.2)⟩⟩

theorem times_pos (a d : Nat) (hd : 0 < d) :
    times (frac a 0 d hd) (frac a 0 d hd) = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) := by
  unfold frac
  rw [times_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · rfl
  change a*0+0*a = 0
  rw [Nat.zero_mul, Nat.mul_zero]

theorem times_neg (a d : Nat) (hd : 0 < d) :
    times (frac 0 a d hd) (frac 0 a d hd) = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) := by
  unfold frac
  rw [times_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · exact Nat.zero_add _
  change 0*a+a*0 = 0
  rw [Nat.zero_mul, Nat.mul_zero]

theorem nn_square (q : Q) : nn (times q q) := by
  cases view q with
  | inl w =>
    obtain ⟨a,d,h⟩ := w
    rw [h.down.2 h.down.1, times_pos]
    exact nn_pack _ (Nat.zero_le _)
  | inr w =>
    obtain ⟨a,d,h⟩ := w
    rw [h.down.2.2 h.down.2.1, times_neg]
    exact nn_pack _ (Nat.zero_le _)

instance base : Base Q where
  zero := pack Raw.zero
  one := pack Raw.one
  add := plus
  mul := times
  neg := neg
  inv := inv
  add_assoc := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        plus_pack, plus_pack, plus_pack, plus_pack, Raw.plusA]
  add_comm := by
    intro x y
    unfold plus
    rw [Raw.plusC]
  add_zero := by
    intro x
    rw [← pack_unpack x, plus_pack, Raw.plus_zero]
  add_neg := by
    intro x
    rw [← pack_unpack x, neg_pack, plus_pack]
    exact (pack_eq _ _).mpr (Raw.plus_opp _)
  mul_assoc := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        times_pack, times_pack, times_pack, times_pack, Raw.timesA]
  mul_comm := by
    intro x y
    unfold times
    rw [Raw.timesC]
  mul_one := by
    intro x
    rw [← pack_unpack x, times_pack, Raw.times_one]
  mul_add := by
    intro x y z
    rw [← pack_unpack x, ← pack_unpack y, ← pack_unpack z,
        plus_pack, times_pack, times_pack, times_pack, plus_pack]
    exact (pack_eq _ _).mpr (Raw.times_plus _ _ _)
  mul_inv := by
    intro x hx
    have h : ¬ Raw.eqv (unpack x) Raw.zero :=
      fun k => hx ((pack_unpack x).symm.trans ((pack_eq _ _).mpr k))
    apply (pack_eq _ _).mpr
    exact Raw.trans (Raw.times_congr (Raw.refl _) (unpack_pack _)) (Raw.times_recip _ h)
  inv_zero := (pack_eq _ _).mpr (Raw.recip_zero _ (unpack_pack _))
  one_ne_zero := fun h => Raw.one_ne_zero ((pack_eq _ _).mp h)
  dec := decideEq
  pos := nn
  pos_square := nn_square
  pos_add := fun _ _ hx hy => nn_pack _ (Raw.nn_plus hx hy)
  pos_cancel := fun x _ hx hy h =>
    (pack_unpack x).symm.trans ((pack_eq _ _).mpr
      (Raw.nn_cancel_plus hx hy ((pack_eq _ _).mp h)))

theorem sq_pos (a d : Nat) (hd : 0 < d) :
    frac a 0 d hd * frac a 0 d hd = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) :=
  times_pos a d hd

theorem sq_neg (a d : Nat) (hd : 0 < d) :
    frac 0 a d hd * frac 0 a d hd = frac (a*a) 0 (d*d) (Nat.mul_pos hd hd) :=
  times_neg a d hd

end Concise.FieldModel.Rational

/-!
Square roots of naturals and rational obstructions.

Starting at step 1, double the step until its square exceeds the input.
On return, compare the input with the square of each midpoint. The extra
natural argument bounds recursion only. No division is needed.
-/

namespace Concise.FieldModel.Rational.Square

def Bracket (m s : Nat) := {k : Nat // k*k ≤ m ∧ m < (k+s)*(k+s)}

def bisect (m s : Nat) (h : Bracket m (s+s)) : Bracket m s :=
  let k := h.val
  if e : m < (k+s)*(k+s) then ⟨k, h.property.1, e⟩
  else ⟨k+s, Nat.le_of_not_lt e, by
    rw [Nat.add_assoc]
    exact h.property.2⟩

def search (m : Nat) : (fuel s : Nat) → 0 < s → m < s + fuel → Bracket m s
  | 0, s, hs, h =>
    ⟨0, Nat.zero_le _, by
      rw [Nat.zero_add]
      exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right s hs)⟩
  | n+1, s, hs, h =>
    if e : m < s*s then ⟨0, Nat.zero_le _, by rw [Nat.zero_add]; exact e⟩
    else
      have bound : m < s+s+n := by
        apply Nat.lt_of_lt_of_le h
        rw [Nat.add_comm n 1, ← Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.add_le_add_left hs s) n
      bisect m s (search m n (s+s) (Nat.add_pos_left hs s) bound)

def floorRoot (m : Nat) : Bracket m 1 :=
  search m m 1 (Nat.succ_pos 0) (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)

theorem square_product (a b : Nat) : a*b*(a*b) = a*a*(b*b) := by
  rw [N.mul_assoc, N.mul_left_comm b a b, N.mul_assoc]

theorem lt_of_square_lt {a b : Nat} (h : a*a < b*b) : a < b :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h (Nat.mul_le_mul e e))

/-- A cross product identity transfers the square equation to a new fraction. -/
theorem transfer {m a b c d : Nat} (hb : 0 < b)
    (eq : a*a = m*(b*b)) (cross : c*b = a*d) : c*c = m*(d*d) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb hb)
  rw [← square_product, cross, square_product, eq, N.mul_right_comm]

/-- If a/b has square m, strictly between consecutive squares, replace it by
    (m*b - k*a)/(a - k*b). The replacement has a smaller positive denominator. -/
theorem descend {m k a b : Nat} (lo : k*k < m) (hi : m < (k+1)*(k+1))
    (hb : 0 < b) (eq : a*a = m*(b*b)) :
    ∃ c d : Nat, 0 < d ∧ d < b ∧ c*c = m*(d*d) := by
  have low : k*b < a := by
    apply lt_of_square_lt
    rw [square_product, eq]
    exact Nat.mul_lt_mul_of_pos_right lo (Nat.mul_pos hb hb)
  have high : a < k*b + b := by
    rw [← Nat.succ_mul]
    apply lt_of_square_lt
    rw [square_product, eq]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos hb hb)
  let d := a - k*b
  have remEq : k*b + d = a := N.add_sub_of_le (Nat.le_of_lt low)
  have dlt : d < b := by
    apply Nat.lt_of_add_lt_add_left (n := k*b)
    rw [remEq]
    exact high
  have balance : (k*a)*b + a*d = (m*b)*b := by
    rw [N.mul_right_comm k, Nat.mul_comm (k*b), ← Nat.mul_add, remEq, eq, N.mul_assoc]
  have ka : k*a ≤ m*b := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [← balance]
    exact Nat.le_add_right _ _
  refine ⟨m*b-k*a, d, N.sub_pos_of_lt low, dlt, transfer hb eq ?_⟩
  apply N.add_left_cancel (a := (k*a)*b)
  rw [← N.add_mul, N.add_sub_of_le ka, balance]

theorem irrational {m k : Nat} (lo : k*k < m) (hi : m < (k+1)*(k+1))
    {a b : Nat} (hb : 0 < b) (eq : a*a = m*(b*b)) : False := by
  suffices ∀ n a b : Nat, b ≤ n → 0 < b → a*a = m*(b*b) → False from
    this b a b (Nat.le_refl b) hb eq
  intro n
  induction n with
  | zero => exact fun _ _ le pos _ => Nat.not_le_of_gt pos le
  | succ n ih =>
    intro x y le pos square
    obtain ⟨c, d, hd, dy, newEq⟩ := descend lo hi pos square
    exact ih c d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le dy le)) hd newEq

/-- Either give an integer square root or rule out *every* rational root. -/
def test (m : Nat) :
    {k : Nat // k*k = m} ⊕ PLift (∀ a b : Nat, 0 < b → a*a ≠ m*(b*b)) :=
  let k := floorRoot m
  if e : k.val*k.val = m then .inl ⟨k.val, e⟩
  else .inr ⟨fun _ _ => irrational (Nat.lt_of_le_of_ne k.property.1 e) k.property.2⟩

end Concise.FieldModel.Rational.Square

/-!
For n ≥ 0 and d > 0, n/d is a rational square iff n*d is an integer
square. If n*d = k², the root is k/d. Conversely, a rational root a/b
of n/d yields the rational root (a*d)/b of n*d. The preceding descent proof
rules this out when the integer test fails. Fractions need no reduction.
-/
namespace Concise.FieldModel.Rational
open Base

namespace Square

theorem as_fraction (x : Q) :
    ∃ a b : Nat, ∃ hb : 0 < b, x*x = frac (a*a) 0 (b*b) (Nat.mul_pos hb hb) := by
  cases view x with
  | inl w =>
    obtain ⟨a, b, h⟩ := w
    refine ⟨a, b, h.down.1, ?_⟩
    exact (congrArg (fun y : Q => y*y) (h.down.2 h.down.1)).trans (sq_pos _ _ _)
  | inr w =>
    obtain ⟨a, b, h⟩ := w
    refine ⟨a, b, h.down.2.1, ?_⟩
    exact (congrArg (fun y : Q => y*y) (h.down.2.2 h.down.2.1)).trans (sq_neg _ _ _)

theorem cross {a b n d : Nat} {hb : 0 < b} {hd : 0 < d} :
    frac a 0 b hb = frac n 0 d hd ↔ a*d = n*b := by
  apply (frac_eq a 0 b n 0 d hb hd).trans
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]

theorem negative {n d : Nat} (hn : 0 < n) (hd : 0 < d) (x : Q) :
    x*x ≠ frac 0 n d hd := by
  intro eq
  obtain ⟨a, b, hb, h⟩ := as_fraction x
  have z := (frac_eq _ _ _ _ _ _ _ _).mp (h.symm.trans eq)
  rw [Nat.zero_mul, Nat.zero_mul] at z
  have pos := Nat.add_pos_left (Nat.mul_pos hn (Nat.mul_pos hb hb)) (a*a*d)
  rw [Nat.add_comm, z] at pos
  exact Nat.lt_irrefl 0 pos

theorem nonsquare {n d : Nat} (hd : 0 < d)
    (no : ∀ a b : Nat, 0 < b → a*a ≠ n*d*(b*b)) (x : Q) :
    x*x ≠ frac n 0 d hd := by
  intro eq
  obtain ⟨a, b, hb, h⟩ := as_fraction x
  have z := cross.mp (h.symm.trans eq)
  apply no (a*d) b hb
  rw [square_product, ← N.mul_assoc, z, N.mul_right_comm]

theorem witness {n d k : Nat} (hd : 0 < d) (e : k*k = n*d) :
    frac k 0 d hd * frac k 0 d hd = frac n 0 d hd := by
  rw [sq_pos]
  apply cross.mpr
  rw [e, N.mul_assoc]

def solve (q : Q) : {x : Q // x*x = q} ⊕ PLift (∀ x : Q, x*x ≠ q) :=
  match view q with
  | .inr ⟨_, _, h⟩ =>
    .inr ⟨fun x eq =>
      negative h.down.1 h.down.2.1 x (eq.trans (h.down.2.2 h.down.2.1))⟩
  | .inl ⟨n, d, h⟩ =>
    let hd := h.down.1
    let eq := h.down.2 hd
    match test (n*d) with
    | .inl k => .inl ⟨frac k.val 0 d hd, (witness hd k.property).trans eq.symm⟩
    | .inr no => .inr ⟨fun x e => nonsquare hd no.down x (e.trans eq)⟩

end Square

instance roots : Roots Q := ⟨Square.solve⟩

end Concise.FieldModel.Rational
