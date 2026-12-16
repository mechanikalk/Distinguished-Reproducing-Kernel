import ReturnCubicLineQuarticInt

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 750000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Rational

/-- A common denominator clears the three coefficients at once. -/
def cu_common (a b c : Rational.Q) : Nat := cu_den a * cu_den b * cu_den c

theorem cu_common_pos (a b c : Rational.Q) : 0 < cu_common a b c :=
  Nat.mul_pos (Nat.mul_pos (cu_den_pos a) (cu_den_pos b)) (cu_den_pos c)

theorem cu_common_clear (a b c : Rational.Q) :
    let d := cu_nat (cu_common a b c)
    cu_int (d*a) ∧ cu_int (d*b) ∧ cu_int (d*c) := by
  dsimp only [cu_common]
  rw [cu_nat_mul,cu_nat_mul]
  refine ⟨?_,?_,?_⟩
  · rw [show cu_nat (cu_den a)*cu_nat (cu_den b)*cu_nat (cu_den c)*a =
        cu_nat (cu_den a)*a*(cu_nat (cu_den b)*cu_nat (cu_den c)) by bring_nf]
    exact cu_int_mul (cu_clear a) (cu_int_mul (cu_int_nat _) (cu_int_nat _))
  · rw [show cu_nat (cu_den a)*cu_nat (cu_den b)*cu_nat (cu_den c)*b =
        cu_nat (cu_den b)*b*(cu_nat (cu_den a)*cu_nat (cu_den c)) by bring_nf]
    exact cu_int_mul (cu_clear b) (cu_int_mul (cu_int_nat _) (cu_int_nat _))
  rw [mulA _ _ c]
  exact cu_int_mul (cu_int_mul (cu_int_nat _) (cu_int_nat _)) (cu_clear c)

/-- Multipliers clearing 1, x, x² and x³. -/
def cu_lattice (x d : Rational.Q) : Prop :=
  cu_int d ∧ cu_int (d*x) ∧ cu_int (d*x*x) ∧ cu_int (d*x*x*x)

theorem cu_start (x : Rational.Q) :
    cu_lattice x (cu_nat (cu_common x (x*x) (x*x*x))) := by
  obtain ⟨p,q,r⟩ := cu_common_clear x (x*x) (x*x*x)
  rw [← mulA] at q
  rw [← mulA, ← mulA] at r
  exact ⟨cu_int_nat _,p,q,r⟩

theorem cu_shift {x d a b c : Rational.Q}
    (h : cu_lattice x d) (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) : cu_lattice x (d*x) := by
  refine ⟨h.2.1,h.2.2.1,h.2.2.2,?_⟩
  have e : d*x*x*x*x = -(a*(d*x*x) + b*(d*x) + c*d) := by
    apply Quadratic.sub_zero
    calc
      _ = d*(x*x*x*x + a*(x*x) + b*x + c) := by bring_nf
      _ = Base.zero := by rw [eq,mul_zero]
  rw [e]
  exact cu_int_neg (cu_int_add (cu_int_add (cu_int_mul ha h.2.2.1)
    (cu_int_mul hb h.2.1)) (cu_int_mul hc h.1))

theorem cu_reduce {x d e k : Rational.Q} (hd : cu_lattice x d)
    (he : cu_lattice x e) (hk : cu_int k) : cu_lattice x (e + -(d*k)) := by
  have work {u v : Rational.Q} (p : cu_int u) (q : cu_int v) :
      cu_int (u + -(v*k)) := cu_int_add p (cu_int_neg (cu_int_mul q hk))
  refine ⟨work he.1 hd.1,?_,?_,?_⟩
  · rw [show (e + -(d*k))*x = e*x + -(d*x*k) by bring_nf]
    exact work he.2.1 hd.2.1
  · rw [show (e + -(d*k))*x*x = e*x*x + -(d*x*x*k) by bring_nf]
    exact work he.2.2.1 hd.2.2.1
  rw [show (e + -(d*k))*x*x*x = e*x*x*x + -(d*x*x*x*k) by bring_nf]
  exact work he.2.2.2 hd.2.2.2

/-- A rational root of an integral monic quartic is integral. If d clears
    the powers up to degree three then so does dx by the equation. Reducing
    dx modulo d produces a smaller such denominator unless x is integral. -/
theorem cu_integral_root {x a b c : Rational.Q}
    (ha : cu_int a) (hb : cu_int b) (hc : cu_int c)
    (eq : x*x*x*x + a*(x*x) + b*x + c = Base.zero) : cu_int x := by
  suffices ∀ n d : Nat, d ≤ n → 0 < d → cu_lattice x (cu_nat d) → cu_int x from
    this _ _ (Nat.le_refl _) (cu_common_pos _ _ _) (cu_start x)
  intro n
  induction n with
  | zero => exact fun _ le pos _ => (Nat.not_le_of_gt pos le).elim
  | succ n ih =>
    intro d le pos h
    obtain ⟨k,r,hk,lt,split⟩ := cu_remainder _ h.2.1 d pos
    cases r with
    | zero =>
      rw [cu_nat_zero,add0] at split
      have e : x = k := by
        apply Quadratic.sub_zero
        apply Quadratic.factor_zero (cu_nat_nz pos)
        rw [mulD,mul_neg,split,addN]
      rw [e]
      exact hk
    | succ r =>
      have hr := cu_reduce h (cu_shift h ha hb hc eq) hk
      rw [split,addC (cu_nat d*k),addA,addN,add0] at hr
      exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)) (Nat.succ_pos r) hr

#print axioms cu_common
#print axioms cu_common_pos
#print axioms cu_common_clear
#print axioms cu_lattice
#print axioms cu_start
#print axioms cu_shift
#print axioms cu_reduce
#print axioms cu_integral_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
