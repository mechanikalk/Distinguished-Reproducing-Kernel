import Amgm
namespace Concise.RoundtripReductionDraft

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

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.quotient_upper
#print axioms Concise.RoundtripReductionDraft.half_upper
#print axioms Concise.RoundtripReductionDraft.mul_self_strict
#print axioms Concise.RoundtripReductionDraft.square_mul
#print axioms Concise.RoundtripReductionDraft.newton_upper
#print axioms Concise.RoundtripReductionDraft.two_mul
#print axioms Concise.RoundtripReductionDraft.sqrt_iter_lower
#print axioms Concise.RoundtripReductionDraft.sqrt_iter_upper
