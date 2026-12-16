import SquareNat
import RationalBase

/-!
For n ≥ 0 and d > 0, n/d is a rational square iff n*d is an integer
square. If n*d = k², the root is k/d. Conversely, a rational root a/b
of n/d yields the rational root (a*d)/b of n*d. The descent in SquareNat
rules this out when the integer test fails. Fractions need no reduction.
-/
set_option autoImplicit false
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

theorem criterion (n d : Nat) (hd : 0 < d) :
    (∃ x : Q, x*x = frac n 0 d hd) ↔ ∃ k : Nat, k*k = n*d := by
  constructor
  · rintro ⟨x, eq⟩
    cases test (n*d) with
    | inl k => exact ⟨k.val, k.property⟩
    | inr no => exact (nonsquare hd no.down x eq).elim
  · rintro ⟨k, eq⟩
    exact ⟨_, witness hd eq⟩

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

#print axioms as_fraction
#print axioms cross
#print axioms negative
#print axioms nonsquare
#print axioms witness
#print axioms criterion
#print axioms solve

end Square

instance roots : Roots Q := ⟨Square.solve⟩

#print axioms roots
end Concise.FieldModel.Rational
