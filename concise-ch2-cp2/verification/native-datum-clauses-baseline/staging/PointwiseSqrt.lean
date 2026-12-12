import Batteries.Data.Nat.Basic

/-! Pointwise properties of the actual Newton-iteration implementation.
No replacement square-root function or functional extensionality is used. -/
namespace Concise.RoundtripReductionDraft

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

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.newtonBody
#print axioms Concise.RoundtripReductionDraft.newton_go_congr
#print axioms Concise.RoundtripReductionDraft.newton_go_eq_iter
#print axioms Concise.RoundtripReductionDraft.sqrt_iter_unroll
