import Batteries.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Concise.ConstructiveFormulaDecoder

-- Retain the core Nat-power instance used before the source-module merge.
attribute [local instance 2000] instPowNat instNatPowNat


/-! Pointwise properties of the actual Newton-iteration implementation.
No replacement square-root function or functional extensionality is used. -/
namespace Concise.ConstructiveRoundtrip

def newtonBody (n guess : Nat) (rec : ∀ y : Nat, y < guess → Nat) : Nat :=
  let next := (guess + n / guess) / 2
  if h : next < guess then rec next h else guess

theorem newton_go_congr (n guess fuel₁ fuel₂ : Nat) (h₁ : guess < fuel₁) (h₂ : guess < fuel₂) :
    WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) fuel₁ guess h₁ =
    WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) fuel₂ guess h₂ := by
  induction fuel₁ generalizing guess fuel₂ with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : (guess + n / guess) / 2 < guess then
        WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) fuel₁ _ _ else guess) =
        (if h : (guess + n / guess) / 2 < guess then
        WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) fuel₂ _ _ else guess)
      by_cases hnext : (guess + n / guess) / 2 < guess
      · rw [dif_pos hnext, dif_pos hnext]
        exact ih _ _ _ _
      · rw [dif_neg hnext, dif_neg hnext]

theorem newton_go_eq_iter (n guess fuel : Nat) (h : guess < fuel) :
    WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) fuel guess h = Nat.sqrt.iter n guess := by
  delta Nat.sqrt.iter WellFounded.Nat.fix
  exact newton_go_congr n guess fuel _ h _

theorem sqrt_iter_unroll (n guess : Nat) :
    Nat.sqrt.iter n guess =
      let next := (guess + n / guess) / 2
      if _h : next < guess then Nat.sqrt.iter n next else guess := by
  rw [← newton_go_eq_iter n guess (guess + 1) (Nat.lt_succ_self guess)]
  change (if h : (guess + n / guess) / 2 < guess then
    WellFounded.Nat.fix.go (fun x : Nat => x) (newtonBody n) guess _ _ else guess) = _
  by_cases hnext : (guess + n / guess) / 2 < guess
  · rw [dif_pos hnext, dif_pos hnext]
    exact newton_go_eq_iter _ _ _ _
  · rw [dif_neg hnext, dif_neg hnext]

end Concise.ConstructiveRoundtrip

namespace Concise.ConstructiveRoundtrip

theorem sub_added_right (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact ih

theorem div_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.div.go y hy fuel₁ x h₁ = Nat.div.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.div.go y hy fuel₁ (x-y) _ + 1 else 0) =
        (if h : y ≤ x then Nat.div.go y hy fuel₂ (x-y) _ + 1 else 0)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact congrArg Nat.succ (ih _ _ _ _)
      · rw [dif_neg h, dif_neg h]

theorem div_unroll (x y : Nat) (hy : 0 < y) :
    x / y = if y ≤ x then (x-y)/y+1 else 0 := by
  change Nat.div x y = _
  delta Nat.div
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.div.go y hy x (x-y) _ + 1 else 0) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h]
    change _ = Nat.div (x-y) y + 1
    delta Nat.div
    rw [dif_pos hy]
    exact congrArg Nat.succ (div_go_congr y hy _ _ _ _ _)
  · rw [dif_neg h, if_neg h]

theorem div_small (x y : Nat) (h : x < y) : x / y = 0 := by
  rw [div_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem mod_go_congr (y : Nat) (hy : 0 < y) (fuel₁ fuel₂ x : Nat)
    (h₁ : x < fuel₁) (h₂ : x < fuel₂) :
    Nat.modCore.go y hy fuel₁ x h₁ = Nat.modCore.go y hy fuel₂ x h₂ := by
  induction fuel₁ generalizing fuel₂ x with
  | zero => exact False.elim (Nat.not_lt_zero _ h₁)
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ h₂)
    | succ fuel₂ =>
      change (if h : y ≤ x then Nat.modCore.go y hy fuel₁ (x-y) _ else x) =
        (if h : y ≤ x then Nat.modCore.go y hy fuel₂ (x-y) _ else x)
      by_cases h : y ≤ x
      · rw [dif_pos h, dif_pos h]
        exact ih _ _ _ _
      · rw [dif_neg h, dif_neg h]

theorem modcore_unroll (x y : Nat) (hy : 0 < y) :
    Nat.modCore x y = if y ≤ x then Nat.modCore (x-y) y else x := by
  delta Nat.modCore
  rw [dif_pos hy]
  change (if h : y ≤ x then Nat.modCore.go y hy x (x-y) _ else x) = _
  by_cases h : y ≤ x
  · rw [dif_pos h, if_pos h, dif_pos hy]
    exact mod_go_congr y hy _ _ _ _ _
  · rw [dif_neg h, if_neg h]

theorem modcore_small (x y : Nat) (h : x < y) : Nat.modCore x y = x := by
  rw [modcore_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem modcore_eq_mod (x y : Nat) (hy : 0 < y) : Nat.modCore x y = x % y := by
  cases x with
  | zero => exact modcore_small 0 y hy
  | succ x =>
    change Nat.modCore (x+1) y = if y ≤ x+1 then Nat.modCore (x+1) y else x+1
    by_cases h : y ≤ x+1
    · rw [if_pos h]
    · rw [if_neg h]
      exact modcore_small _ _ (Nat.lt_of_not_ge h)

theorem mod_unroll (x y : Nat) (hy : 0 < y) :
    x % y = if y ≤ x then (x-y)%y else x := by
  rw [← modcore_eq_mod x y hy, modcore_unroll x y hy]
  by_cases h : y ≤ x
  · rw [if_pos h, if_pos h]
    exact modcore_eq_mod _ _ hy
  · rw [if_neg h, if_neg h]

theorem mod_small (x y : Nat) (h : x < y) : x % y = x := by
  rw [mod_unroll x y (Nat.lt_of_le_of_lt (Nat.zero_le _) h)]
  exact if_neg (Nat.not_le_of_gt h)

theorem tagged_div (k n r : Nat) (hk : 0 < k) (hr : r < k) : (k*n+r)/k=n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact div_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, div_unroll _ k hk, if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]

theorem tagged_mod (k n r : Nat) (hr : r < k) : (k*n+r)%k=r := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact mod_small r k hr
  | succ n ih =>
    have he : k*(n+1)+r = (k*n+r)+k := Nat.add_right_comm (k*n) k r
    rw [he, mod_unroll _ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hr),
      if_pos (Nat.le_add_left k (k*n+r)), sub_added_right, ih]

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

theorem add_mul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem pow_add (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, mul_assoc]

theorem le_add_witness {m n : Nat} (h : m ≤ n) : ∃ k, n = m+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,congrArg Nat.succ hk⟩

theorem sub_add_of_le (a b : Nat) (h : b ≤ a) : a-b+b=a := by
  obtain ⟨k,hk⟩ := le_add_witness h
  rw [hk, Nat.add_comm b k, sub_added_right]

theorem division_decomposition (n g : Nat) (hg : 0 < g) : g*(n/g)+n%g=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [div_unroll n g hg, mod_unroll n g hg]
    by_cases hle : g ≤ n
    · rw [if_pos hle, if_pos hle, Nat.mul_succ, Nat.add_right_comm]
      exact (congrArg (fun x => x+g) (ih _ (Nat.sub_lt (Nat.lt_of_lt_of_le hg hle) hg))).trans (sub_add_of_le n g hle)
    · rw [if_neg hle, if_neg hle, Nat.mul_zero, Nat.zero_add]

theorem mul_le_from_div (g n : Nat) (h : g ≤ n/g) : g*g ≤ n := by
  cases g with
  | zero => exact Nat.zero_le n
  | succ g =>
    have he := division_decomposition n (g+1) (Nat.zero_lt_succ g)
    exact he ▸ Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)

end Concise.ConstructiveRoundtrip

namespace Concise.ConstructiveRoundtrip

theorem amgm_left_expand (a b : Nat) :
    4*(a+1)*(b+1) = 4*a*b + (4*a+4*b+4) := by
  rw [Nat.mul_succ 4 a, Nat.mul_succ (4*a+4) b, add_mul,
    Nat.add_assoc (4*a*b) (4*b) (4*a+4), Nat.add_left_comm (4*b) (4*a) 4,
    ← Nat.add_assoc (4*a) (4*b) 4]

theorem square_add_two (x : Nat) : (x+2)*(x+2) = x*x+(4*x+4) := by
  rw [Nat.mul_add, add_mul x 2 x, Nat.mul_comm (x+2) 2, Nat.mul_add,
    Nat.add_assoc (x*x) (2*x) (2*x+2*2), ← Nat.add_assoc (2*x) (2*x) (2*2)]
  exact congrArg (fun t => x*x+(t+4)) (add_mul 2 2 x).symm

theorem amgm_right_expand (a b : Nat) :
    ((a+1)+(b+1))*((a+1)+(b+1)) = (a+b)*(a+b)+(4*a+4*b+4) := by
  have he : (a+1)+(b+1) = (a+b)+2 :=
    (Nat.add_assoc a 1 (b+1)).trans
      ((congrArg (Nat.add a) (Nat.add_left_comm 1 b 1)).trans (Nat.add_assoc a b 2).symm)
  rw [he, square_add_two, Nat.mul_add 4 a b]

theorem arithmetic_amgm (a b : Nat) : 4*a*b ≤ (a+b)*(a+b) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    exact Nat.zero_le _
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero]
      exact Nat.zero_le _
    | succ b =>
      rw [amgm_left_expand, amgm_right_expand]
      exact Nat.add_le_add_right (ih b) _

end Concise.ConstructiveRoundtrip

namespace Concise.ConstructiveRoundtrip

theorem quotient_upper (n g : Nat) (hg : 0 < g) : n < g*(n/g+1) := by
  calc
    n = g*(n/g)+n%g := (division_decomposition n g hg).symm
    _ < g*(n/g)+g := Nat.add_lt_add_left (Nat.mod_lt n hg) _
    _ = g*(n/g+1) := (Nat.mul_succ _ _).symm

theorem half_upper (s : Nat) : s+1 ≤ 2*(s/2+1) := by
  have h := Nat.succ_le_succ (Nat.le_of_lt_succ (Nat.mod_lt s (by decide : 0<2)))
  calc
    s+1 = (2*(s/2)+s%2)+1 := congrArg Nat.succ (division_decomposition s 2 (by decide)).symm
    _ = 2*(s/2)+(s%2+1) := Nat.add_assoc _ _ _
    _ ≤ 2*(s/2)+2 := Nat.add_le_add_left h _
    _ = 2*(s/2+1) := (Nat.mul_succ _ _).symm

theorem mul_self_strict {a b : Nat} (h : a<b) : a*a < b*b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem square_mul (a b : Nat) : (a*b)*(a*b)=(a*a)*(b*b) := by
  rw [mul_assoc a b (a*b), ← mul_assoc b a b, Nat.mul_comm b a,
    mul_assoc a b b, ← mul_assoc a a (b*b)]

theorem newton_upper (n g : Nat) (hg : 0<g) :
    n < ((g+n/g)/2+1)*((g+n/g)/2+1) := by
  let m := (g+n/g)/2
  have hhalf : g+n/g+1 ≤ 2*(m+1) := half_upper _
  have hsum : g*g+n < 2*g*(m+1) := by
    calc
      g*g+n < g*g+g*(n/g+1) := Nat.add_lt_add_left (quotient_upper n g hg) _
      _ = g*(g+n/g+1) := (Nat.mul_add g g (n/g+1)).symm
      _ ≤ g*(2*(m+1)) := Nat.mul_le_mul_left g hhalf
      _ = 2*g*(m+1) := by rw [← mul_assoc, Nat.mul_comm g 2]
  have hp : (4*(g*g))*n < (4*(g*g))*((m+1)*(m+1)) := by
    calc
      _ ≤ (g*g+n)*(g*g+n) := arithmetic_amgm (g*g) n
      _ < (2*g*(m+1))*(2*g*(m+1)) := mul_self_strict hsum
      _ = _ := by rw [square_mul (2*g) (m+1), square_mul 2 g]
  apply Nat.lt_of_not_ge
  intro hbad
  exact Nat.not_le_of_gt hp (Nat.mul_le_mul_left _ hbad)

theorem two_mul (g : Nat) : 2*g=g+g := by
  rw [show (2:Nat)=1+1 from rfl, add_mul, Nat.one_mul]

theorem sqrt_iter_lower (n g : Nat) : Nat.sqrt.iter n g*Nat.sqrt.iter n g ≤ n := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [sqrt_iter_unroll]
    by_cases hnext : (g+n/g)/2<g
    · rw [dif_pos hnext]
      exact ih _ hnext
    · rw [dif_neg hnext]
      have hdiv : g ≤ n/g := by
        apply Nat.le_of_not_gt
        intro hbad
        have hdouble : 2*g ≤ g+n/g := by
          calc
            2*g ≤ 2*((g+n/g)/2) := Nat.mul_le_mul_left 2 (Nat.le_of_not_gt hnext)
            _ ≤ 2*((g+n/g)/2)+(g+n/g)%2 := Nat.le_add_right _ _
            _ = g+n/g := division_decomposition _ _ (by decide)
        rw [two_mul] at hdouble
        exact Nat.not_le_of_gt (Nat.add_lt_add_left hbad g) hdouble
      exact mul_le_from_div g n hdiv

theorem sqrt_iter_upper (n g : Nat) (hu : n<(g+1)*(g+1)) :
    n < (Nat.sqrt.iter n g+1)*(Nat.sqrt.iter n g+1) := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [sqrt_iter_unroll]
    by_cases hnext : (g+n/g)/2<g
    · rw [dif_pos hnext]
      exact ih _ hnext (newton_upper n g (Nat.lt_of_le_of_lt (Nat.zero_le _) hnext))
    · rw [dif_neg hnext]
      exact hu

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

theorem sqrt_lower (n : Nat) : Nat.sqrt n*Nat.sqrt n ≤ n := by
  delta Nat.sqrt
  by_cases hn : n≤1
  · rw [if_pos hn]
    cases n with
    | zero => exact Nat.zero_le 0
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
  · rw [if_neg hn]
    exact sqrt_iter_lower _ _

/-- The exact general invariant needed for the pinned initial guess; a
hypothesis here is supplied by a separate logarithm bound, not by the public
roundtrip endpoint. -/
theorem sqrt_upper_of_initial (n : Nat)
    (hi : n < ((1 <<< (n.log2/2+1))+1)*((1 <<< (n.log2/2+1))+1)) :
    n < (Nat.sqrt n+1)*(Nat.sqrt n+1) := by
  delta Nat.sqrt
  by_cases hn : n≤1
  · rw [if_pos hn]
    cases n with
    | zero => exact Nat.zero_lt_succ 0
    | succ n =>
      cases n with
      | zero => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
      | succ n => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
  · rw [if_neg hn]
    exact sqrt_iter_upper _ _ hi

theorem sqrt_unique_of_upper (n q : Nat)
    (hu : n<(Nat.sqrt n+1)*(Nat.sqrt n+1))
    (hlo : q*q ≤ n) (hhi : n<(q+1)*(q+1)) : Nat.sqrt n=q := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_le_of_gt hhi
      (Nat.le_trans (Nat.mul_self_le_mul_self h) (sqrt_lower n))
  · apply Nat.le_of_not_gt
    intro h
    exact Nat.not_le_of_gt hu
      (Nat.le_trans (Nat.mul_self_le_mul_self h) hlo)

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

theorem shift_left_eq (a b : Nat) : a <<< b = a*2^b := by
  induction b generalizing a with
  | zero => exact (Nat.mul_one a).symm
  | succ b ih =>
    change (2*a) <<< b = a*2^(b+1)
    rw [ih, Nat.pow_succ, Nat.mul_comm 2 a, mul_assoc, Nat.mul_comm 2 (2^b)]

theorem one_shiftLeft (b : Nat) : 1 <<< b = 2^b :=
  (shift_left_eq 1 b).trans (Nat.one_mul _)

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

/-- The literal fuel recursor in pinned Nat.log2; its diagonal is definitionally
that existing function. It is a proof interface, not a changed logarithm. -/
noncomputable def logFuel (fuel n : Nat) : Nat :=
  fuel.rec (fun _ => 0) (fun _ ih n => (Nat.ble 2 n).rec 0 ((ih (n/2)).succ)) n

theorem half_lt (n : Nat) (hn : 2≤n) : n/2<n := by
  have hlo : 2*(n/2)≤n := by
    calc
      _ ≤ 2*(n/2)+n%2 := Nat.le_add_right _ _
      _ = n := division_decomposition n 2 (by decide)
  cases he : n/2 with
  | zero => exact Nat.lt_of_lt_of_le (by decide : 0<2) hn
  | succ q =>
    have hq : q+1 < 2*(q+1) := by
      rw [two_mul]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ q)
    rw [he] at hlo
    exact Nat.lt_of_lt_of_le hq hlo

theorem log_fuel_upper (fuel n : Nat) (hn : n≤fuel) : n<2^(logFuel fuel n+1) := by
  induction fuel generalizing n with
  | zero =>
    cases hn
    exact Nat.zero_lt_succ 1
  | succ fuel ih =>
    cases hb : Nat.ble 2 n with
    | false =>
      have hn2 : n<2 := by
        apply Nat.lt_of_not_ge
        intro hbad
        have he := Nat.ble_eq_true_of_le hbad
        rw [hb] at he
        cases he
      change n < @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 ((Nat.ble 2 n).rec 0 ((logFuel fuel (n/2)).succ)+1)
      rw [hb]
      exact hn2
    | true =>
      have hq := half_lt n (Nat.le_of_ble_eq_true hb)
      have hif := ih (n/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq hn))
      change n < @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 ((Nat.ble 2 n).rec 0 ((logFuel fuel (n/2)).succ)+1)
      rw [hb]
      calc
        n < 2*(n/2+1) := quotient_upper n 2 (by decide)
        _ ≤ 2*2^(logFuel fuel (n/2)+1) := Nat.mul_le_mul_left 2 hif
        _ = 2^((logFuel fuel (n/2)+1)+1) := (Nat.mul_comm 2 _).trans (Nat.pow_succ 2 _).symm

theorem log2_upper (n : Nat) : n<2^(n.log2+1) :=
  log_fuel_upper n n (Nat.le_refl n)

theorem initial_sqrt_guess_upper (n : Nat) :
    n < ((1 <<< (n.log2/2+1))+1)*((1 <<< (n.log2/2+1))+1) := by
  have he : n.log2+1 ≤ (n.log2/2+1)+(n.log2/2+1) := by
    rw [← two_mul]
    exact half_upper _
  have hp := Nat.pow_le_pow_right (by decide : 0<2) he
  have hn : n<2^(n.log2/2+1)*2^(n.log2/2+1) := by
    rw [← pow_add]
    exact Nat.lt_of_lt_of_le (log2_upper n) hp
  rw [one_shiftLeft]
  exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

theorem pair_left_le (a b : Nat) : a ≤ Nat.pair a b := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    exact Nat.le_add_left _ _
  · rw [if_neg h]
    exact Nat.le_trans (Nat.le_add_left a (a*a)) (Nat.le_add_right _ _)

theorem self_le_square (n : Nat) : n ≤ n*n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ n => exact Nat.le_mul_of_pos_left (n+1) (Nat.zero_lt_succ n)

theorem pair_right_le (a b : Nat) : b ≤ Nat.pair a b := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    exact Nat.le_trans (self_le_square b) (Nat.le_add_right _ _)
  · rw [if_neg h]
    exact Nat.le_add_left _ _

theorem code_child_lt {x p fuel k r : Nat} (hx : x≤p) (hk : 0<k) (hr : 0<r)
    (hc : k*p+r < fuel+1) : x<fuel := by
  have hp : p≤k*p := Nat.le_mul_of_pos_left p hk
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.le_trans hx hp) (Nat.lt_add_of_pos_right hr))
    (Nat.le_of_lt_succ hc)

theorem square_add_one (q : Nat) : (q+1)*(q+1)=q*q+(q+q+1) := by
  rw [Nat.mul_succ, add_mul q 1 q, Nat.one_mul, Nat.add_assoc, Nat.add_assoc q q 1]

end Concise.ConstructiveRoundtrip
namespace Concise.ConstructiveRoundtrip

theorem sqrt_upper (n : Nat) : n<(Nat.sqrt n+1)*(Nat.sqrt n+1) :=
  sqrt_upper_of_initial n (initial_sqrt_guess_upper n)

theorem sqrt_unique (n q : Nat) (hlo : q*q≤n) (hhi : n<(q+1)*(q+1)) : Nat.sqrt n=q :=
  sqrt_unique_of_upper n q (sqrt_upper n) hlo hhi

theorem sqrt_square_band (q a : Nat) (ha : a≤q+q) : Nat.sqrt (q*q+a)=q := by
  apply sqrt_unique
  · exact Nat.le_add_right _ _
  · rw [square_add_one]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le ha) _

theorem sub_added_left (a b : Nat) : a+b-a=b :=
  (congrArg (fun x => x-a) (Nat.add_comm a b)).trans (sub_added_right b a)

theorem unpair_pair (a b : Nat) : Nat.unpair (Nat.pair a b)=(a,b) := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    have hs := sqrt_square_band b a (Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_right b b))
    delta Nat.unpair
    rw [hs]
    dsimp only
    rw [sub_added_left, if_pos h]
  · rw [if_neg h]
    have hs : Nat.sqrt (a*a+a+b)=a := by
      rw [Nat.add_assoc]
      exact sqrt_square_band a (a+b) (Nat.add_le_add_left (Nat.le_of_not_gt h) a)
    delta Nat.unpair
    rw [hs]
    dsimp only
    rw [Nat.add_assoc, sub_added_left,
      if_neg (Nat.not_lt_of_ge (Nat.le_add_right a b)), sub_added_left]

end Concise.ConstructiveRoundtrip

/-! Direct round trips for the existing native arithmetic/formula syntax and
unchanged numerical encoding. The structural decoders are proved correct on
encoded data directly, without inherited logical decoders or compatibility.
Fuel bounds are internal; the three public wrappers have no extra premise. -/
namespace Concise.ConstructiveRoundtrip
open Drk.Logicality.NativeArithmetic

theorem decodeATermFuel_encode (a : ATerm) (fuel : Nat) (h : encodeATerm a < fuel) :
    Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm a) = some a := by
  induction a generalizing fuel with
  | lit n =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeATermFuel (fuel + 1) (4 * n + 0) = some (.lit n)
      rw [Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 n 0 (by decide), if_pos rfl,
        tagged_div 4 n 0 (by decide) (by decide)]
  | ref i =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 i 1 (by decide),
        if_neg (by decide), if_pos rfl, tagged_div 4 i 1 (by decide) (by decide)]
  | plus a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeATerm a < fuel :=
        code_child_lt (pair_left_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<2) h
      have hr : encodeATerm b < fuel :=
        code_child_lt (pair_right_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<2) h
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 4 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm b)).bind (fun b => some (ATerm.plus a b)) = some (ATerm.plus a b)
      rw [hb fuel hr]
      rfl
  | times a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeATerm a < fuel :=
        code_child_lt (pair_left_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<3) h
      have hr : encodeATerm b < fuel :=
        code_child_lt (pair_right_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<3) h
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 4 _ 3 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm b)).bind (fun b => some (ATerm.times a b)) = some (ATerm.times a b)
      rw [hb fuel hr]
      rfl

theorem decodeATerm_encode (a : ATerm) : Concise.ConstructiveCodecs.decodeATerm (encodeATerm a) = some a :=
  decodeATermFuel_encode a _ (Nat.lt_succ_self _)

theorem decodeEquation_encode (e : Equation) : Concise.ConstructiveCodecs.decodeEquation (encodeEquation e) = some e := by
  rw [Concise.ConstructiveCodecs.decodeEquation, encodeEquation, unpair_pair, decodeATerm_encode]
  change (Concise.ConstructiveCodecs.decodeATerm (encodeATerm e.2)).bind _ = some e
  rw [decodeATerm_encode]
  rfl

theorem decodeNFormulaFuel_encode (φ : NFormula) (fuel : Nat) (h : encodeNFormula φ < fuel) :
    Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula φ) = some φ := by
  induction φ generalizing fuel with
  | equal a b =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeNFormulaFuel (fuel + 1) (5 * encodeEquation (a,b) + 0) = some (.equal a b)
      rw [Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 0 (by decide), if_pos rfl,
        tagged_div 5 _ 0 (by decide) (by decide), decodeEquation_encode]
      rfl
  | conj a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (pair_left_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<1) h
      have hr : encodeNFormula b < fuel :=
        code_child_lt (pair_right_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<1) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 1 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.conj a b)) = some (NFormula.conj a b)
      rw [hb fuel hr]
      rfl
  | disj a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (pair_left_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<2) h
      have hr : encodeNFormula b < fuel :=
        code_child_lt (pair_right_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<2) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.disj a b)) = some (NFormula.disj a b)
      rw [hb fuel hr]
      rfl
  | neg a ha =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (Nat.le_refl _) (by decide : 0<5) (by decide : 0<3) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 3 (by decide) (by decide), ha fuel hl]
      rfl
  | existsReg i body ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hr : encodeNFormula body < fuel :=
        code_child_lt (pair_right_le i (encodeNFormula body)) (by decide : 0<5) (by decide : 0<4) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 4 (by decide) (by decide), unpair_pair, ih fuel hr]
      rfl

/-- Full original formula syntax, including arbitrary registers and binders;
no fuel, closedness, generated-proof or semantic-truth premise. -/
theorem decodeNFormula_encode (φ : NFormula) :
    Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula φ) = some φ :=
  decodeNFormulaFuel_encode φ _ (Nat.lt_succ_self _)

end Concise.ConstructiveRoundtrip
