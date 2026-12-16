import ReturnCubicGapBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Rational

/-- Every integer solution of a³ = 2b³ has both a and b even. Descent on
   a bound on b avoids requiring a lowest-terms representation. -/
theorem cb_parity (a : Nat) : (∃ k, a = 2*k) ∨ (∃ k, a = (2*k).succ) := by
  induction a with
  | zero => exact Or.inl ⟨0,rfl⟩
  | succ a ih =>
    cases ih with
    | inl h =>
      obtain ⟨k,rfl⟩ := h
      exact Or.inr ⟨k,rfl⟩
    | inr h =>
      obtain ⟨k,rfl⟩ := h
      exact Or.inl ⟨k+1,(Nat.mul_succ 2 k).symm⟩

theorem cb_odd_mul {a b : Nat} (ha : ∃ u, a = (2*u).succ) (hb : ∃ v, b = (2*v).succ) :
    ∃ k, a*b = (2*k).succ := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u*b+v, ?_⟩
  rw [hu, Nat.succ_mul, N.mul_assoc, Nat.mul_add, hv, Nat.add_succ]

theorem cb_odd_ne_even (a b : Nat) : (2*a).succ ≠ 2*b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Nat.ne_of_gt (Nat.succ_pos _)
    | succ b => exact fun h => Nat.ne_of_gt (Nat.succ_pos _) (Nat.succ.inj h).symm
  | succ a ih =>
    cases b with
    | zero => exact Nat.ne_of_gt (Nat.succ_pos _)
    | succ b => exact fun h => ih b (Nat.succ.inj (Nat.succ.inj h))

theorem cb_even_cube {a b : Nat} (h : a*a*a = 2*b) : ∃ k, a = 2*k := by
  cases cb_parity a with
  | inl e => exact e
  | inr o =>
    obtain ⟨u,hu⟩ := cb_odd_mul (cb_odd_mul o o) o
    exact (cb_odd_ne_even u b (hu.symm.trans h)).elim

theorem cb_double_cube (a : Nat) : 2*a*(2*a)*(2*a) = 2*(2*(2*(a*a*a))) := by
  rw [Square.square_product, ← N.mul_assoc, N.mul_right_comm (2*2) (a*a) 2,
      N.mul_assoc (2*2*2), N.mul_assoc (2*2), N.mul_assoc 2]

theorem cb_cancel {a b : Nat} (h : 2*a = 2*b) : a = b := by
  rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h

theorem cb_descent (n : Nat) : ∀ a b : Nat, b ≤ n → 0 < b → a*a*a ≠ 2*(b*b*b) := by
  induction n with
  | zero =>
    intro _ b bound hb
    exact (Nat.not_le_of_gt hb bound).elim
  | succ n ih =>
    intro a b bound hb h
    obtain ⟨u,hu⟩ := cb_even_cube h
    rw [hu, cb_double_cube] at h
    have h' := (cb_cancel h).symm
    obtain ⟨v,hv⟩ := cb_even_cube h'
    rw [hv, cb_double_cube] at h'
    rw [hv] at bound hb
    have pos : 0 < v := by
      cases v with
      | zero => exact (Nat.lt_irrefl 0 hb).elim
      | succ v => exact Nat.succ_pos v
    have less : v < 2*v := by
      rw [Nat.succ_mul, Nat.one_mul]
      exact Nat.add_lt_add_left pos v
    exact ih u v (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less bound)) pos
      (cb_cancel (cb_cancel h')).symm

theorem cb_times (a d b c e : Nat) (hd : 0 < d) (he : 0 < e) :
    frac a 0 d hd * frac b c e he = frac (a*b) (a*c) (d*e) (Nat.mul_pos hd he) := by
  change times _ _ = _
  unfold frac
  rw [times_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · change a*b+0*c = a*b
    rw [Nat.zero_mul, Nat.add_zero]
  · change a*c+0*b = a*c
    rw [Nat.zero_mul, Nat.add_zero]

theorem cb_two : (Base.one + Base.one : Rational.Q) = frac 2 0 1 Nat.zero_lt_one :=
  plus_pack Raw.one Raw.one

/-- The rational ground field misses the real cube root of two. -/
theorem cb_rational : cb_missing Rational.Q := by
  intro x h
  rw [cb_two] at h
  cases Rational.view x with
  | inl w =>
    obtain ⟨a,b,f⟩ := w
    rw [f.down.2 f.down.1, sq_pos, cb_times, Nat.mul_zero] at h
    have bad := Square.cross.mp h
    rw [Nat.mul_one] at bad
    exact cb_descent b a b (Nat.le_refl b) f.down.1 bad
  | inr w =>
    obtain ⟨a,b,f⟩ := w
    rw [f.down.2.2 f.down.2.1, sq_neg, cb_times, Nat.mul_zero] at h
    have bad := (frac_eq _ _ _ _ _ _ _ _).mp h
    rw [Nat.zero_mul, Nat.zero_mul] at bad
    have hb := f.down.2.1
    exact Nat.ne_of_lt (Nat.add_pos_right (a*a*a*1)
      (Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos (Nat.mul_pos hb hb) hb))) bad

#print axioms cb_parity
#print axioms cb_odd_mul
#print axioms cb_odd_ne_even
#print axioms cb_even_cube
#print axioms cb_double_cube
#print axioms cb_cancel
#print axioms cb_descent
#print axioms cb_times
#print axioms cb_two
#print axioms cb_rational
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
