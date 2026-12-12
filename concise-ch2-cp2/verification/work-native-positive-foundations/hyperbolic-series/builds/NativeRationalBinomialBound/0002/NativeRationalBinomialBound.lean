import NativeHyperbolicSeries

/-! Finite Pascal lower bounds for geometric powers, using only rational
arithmetic. These bounds supply a quantitative path to remainder convergence. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeRationalBinomialBound
open NativeHyperbolicSeries (choose choose_zero choose_one)
open Lean.Grind.Semiring

abbrev c (n k : Nat) : Rat := (choose n k : Rat)

theorem c_zero (n : Nat) : c n 0 = 1 := by rw [c,choose_zero]; rfl

theorem c_one (n : Nat) : c n 1 = n := by rw [c,choose_one]

theorem c_succ (n k : Nat) : c (n+1) (k+1) = c n k + c n (k+1) := by
  change ((choose n k + choose n (k+1) : Nat) : Rat) = _
  rw [Rat.natCast_add]

theorem c2 (n : Nat) : c n 2 = (n : Rat)*((n : Rat)-1)/2 := by
  induction n with
  | zero => change (0 : Rat)=0*(0-1)/2; grind
  | succ n ih => rw [c_succ,c_one,ih,Rat.natCast_add]; change _=((n:Rat)+1)*(((n:Rat)+1)-1)/2; grind

theorem c3 (n : Nat) : c n 3 = (n : Rat)*((n : Rat)-1)*((n : Rat)-2)/6 := by
  induction n with
  | zero => change (0 : Rat)=0*(0-1)*(0-2)/6; grind
  | succ n ih => rw [c_succ,c2,ih,Rat.natCast_add]; change _=((n:Rat)+1)*(((n:Rat)+1)-1)*(((n:Rat)+1)-2)/6; grind

theorem c4 (n : Nat) : c n 4 = (n : Rat)*((n : Rat)-1)*((n : Rat)-2)*((n : Rat)-3)/24 := by
  induction n with
  | zero => change (0 : Rat)=0*(0-1)*(0-2)*(0-3)/24; grind
  | succ n ih => rw [c_succ,c3,ih,Rat.natCast_add]; change _=((n:Rat)+1)*(((n:Rat)+1)-1)*(((n:Rat)+1)-2)*(((n:Rat)+1)-3)/24; grind

theorem c5 (n : Nat) : c n 5 = (n : Rat)*((n : Rat)-1)*((n : Rat)-2)*((n : Rat)-3)*((n : Rat)-4)/120 := by
  induction n with
  | zero => change (0 : Rat)=0*(0-1)*(0-2)*(0-3)*(0-4)/120; grind
  | succ n ih => rw [c_succ,c4,ih,Rat.natCast_add]; change _=((n:Rat)+1)*(((n:Rat)+1)-1)*(((n:Rat)+1)-2)*(((n:Rat)+1)-3)*(((n:Rat)+1)-4)/120; grind

theorem c6 (n : Nat) : c n 6 = (n : Rat)*((n : Rat)-1)*((n : Rat)-2)*((n : Rat)-3)*((n : Rat)-4)*((n : Rat)-5)/720 := by
  induction n with
  | zero => change (0 : Rat)=0*(0-1)*(0-2)*(0-3)*(0-4)*(0-5)/720; grind
  | succ n ih => rw [c_succ,c5,ih,Rat.natCast_add]; change _=((n:Rat)+1)*(((n:Rat)+1)-1)*(((n:Rat)+1)-2)*(((n:Rat)+1)-3)*(((n:Rat)+1)-4)*(((n:Rat)+1)-5)/720; grind

def trunc6 (n : Nat) (d : Rat) : Rat :=
  1 + c n 1*d + c n 2*d^2 + c n 3*d^3 + c n 4*d^4 + c n 5*d^5 + c n 6*d^6

theorem trunc6_succ (n : Nat) (d : Rat) :
    trunc6 (n+1) d = (1+d)*trunc6 n d - c n 6*d^7 := by
  simp only [trunc6,c_succ,c_zero]
  grind

theorem trunc6_le_power (n : Nat) (d : Rat) (hd : 0 ≤ d) : trunc6 n d ≤ (1+d)^n := by
  induction n with
  | zero =>
    change 1+0*d+0*d^2+0*d^3+0*d^4+0*d^5+0*d^6 ≤ (1+d)^0
    grind
  | succ n ih =>
    have hn : 0 ≤ c n 6 := Rat.natCast_nonneg
    have he : 0 ≤ c n 6*d^7 := Rat.mul_nonneg hn (Rat.pow_nonneg hd)
    have hmul := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+d by grind)
    rw [trunc6_succ,Rat.pow_succ (1+d) n]
    grind

theorem sixth_term_le_power (n : Nat) (d : Rat) (hd : 0 ≤ d) :
    c n 6*d^6 ≤ (1+d)^n := by
  have h := trunc6_le_power n d hd
  have h1 : 0 ≤ c n 1*d := Rat.mul_nonneg Rat.natCast_nonneg hd
  have h2 : 0 ≤ c n 2*d^2 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hd)
  have h3 : 0 ≤ c n 3*d^3 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hd)
  have h4 : 0 ≤ c n 4*d^4 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hd)
  have h5 : 0 ≤ c n 5*d^5 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg hd)
  unfold trunc6 at h
  grind

theorem product_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  have hb : 0 ≤ b := Rat.le_trans ha hab
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

theorem six_factors_lower (s a b c d e f : Rat) (hs : 0 ≤ s)
    (ha : s ≤ a) (hb : s ≤ b) (hc : s ≤ c) (hd : s ≤ d) (he : s ≤ e) (hf : s ≤ f) :
    s^6 ≤ a*b*c*d*e*f := by
  have h2 : s^2 ≤ a*b := by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using product_le hs hs ha hb
  have h3 := product_le (Rat.pow_nonneg hs (n := 2)) hs h2 hc
  have h4 := product_le (Rat.mul_nonneg (Rat.pow_nonneg hs (n := 2)) hs) hs h3 hd
  have h5 := product_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg hs (n := 2)) hs) hs) hs h4 he
  have h6 := product_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg hs (n := 2)) hs) hs) hs) hs h5 hf
  simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using h6

theorem sixth_coefficient_lower (n : Nat) (hn : 10 ≤ n) : (n : Rat)^6 / 46080 ≤ c n 6 := by
  have hnr : (10 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have h := six_factors_lower ((n : Rat)/2) n ((n : Rat)-1) ((n : Rat)-2)
    ((n : Rat)-3) ((n : Rat)-4) ((n : Rat)-5) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  rw [c6]
  simp only [Rat.pow_succ,Rat.pow_zero] at h ⊢
  grind

/-- A concrete degree-six lower bound for every n≥10. -/
theorem power_lower (n : Nat) (d : Rat) (hn : 10 ≤ n) (hd : 0 ≤ d) :
    (n : Rat)^6*d^6/46080 ≤ (1+d)^n := by
  have h := Rat.mul_le_mul_of_nonneg_right (sixth_coefficient_lower n hn) (Rat.pow_nonneg hd (n := 6))
  have hp := sixth_term_le_power n d hd
  grind

end Concise.NativeRationalBinomialBound
