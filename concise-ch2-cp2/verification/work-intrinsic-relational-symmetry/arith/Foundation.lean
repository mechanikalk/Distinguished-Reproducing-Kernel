import Lean
import Concise.ConstructiveFormulaRoundtrip
import Mathlib.Algebra.Order.CauSeq.Basic

attribute [-instance] LieRing.ofAssociativeRing Field.toEuclideanDomain
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Concise.Front
open Lean Elab Term Meta in
elab "oldType% " n:ident : term => do
  return (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type

universe u_1 u_2 u_3 u_4 u_5 u_6

theorem negZero : oldType% SubtractionMonoid.toSubNegZeroMonoid._proof_1 :=
  fun {α} [_] => SubtractionMonoid.neg_eq_of_add 0 0 (AddZeroClass.zero_add _)

section
attribute [local instance 2200] LinearOrder.toPartialOrder

theorem lowLeft : oldType% min_le_left := by
  intro α inst a b
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]
  · rw [if_neg h]; exact le_of_not_ge h

theorem lowRight : oldType% min_le_right := by
  intro α inst a b
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]

theorem highLeft : oldType% le_max_left := by
  intro α inst a b
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]

theorem highRight : oldType% le_max_right := by
  intro α inst a b
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]
  · rw [if_neg h]; exact le_of_not_ge h

theorem highBound : oldType% max_le := by
  intro α inst a b c h k
  rw [max_def]
  by_cases e : a ≤ b
  · rw [if_pos e]; exact k
  · rw [if_neg e]; exact h

end

/- The Euclidean recursion with its budget exposed. -/
abbrev measure (u : (_ : Nat) ×' Nat) : Nat := PSigma.casesOn u fun m _ => m
def step (u : (_ : Nat) ×' Nat) :
    (∀ y, measure y < measure u → Nat) → Nat :=
  PSigma.casesOn (motive := fun x => (∀ y, measure y < measure x → Nat) → Nat)
    u fun m n f => if h : m = 0 then n else f ⟨n % m, m⟩ (Nat.mod_lt _ (Nat.pos_of_ne_zero h))

def run (f m n : Nat) (h : m < f) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) measure step f ⟨m,n⟩ h

theorem unfoldRun (f m n : Nat) (h : m < f+1) (p : m ≠ 0) :
    run (f+1) m n h = run f (n%m) m
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero p)) (Nat.le_of_lt_succ h)) := by
  change (if k : m = 0 then n else run f (n % m) m
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero k)) (Nat.le_of_lt_succ h))) = _
  rw [dif_neg p]

theorem agree (f g m n : Nat) (hf : m < f) (hg : m < g) :
    run f m n hf = run g m n hg := by
  induction f generalizing g m n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [unfoldRun f _ _ _ (Nat.succ_ne_zero _),unfoldRun g _ _ _ (Nat.succ_ne_zero _)]
        exact ih _ _ _ _ _

theorem runGcd (m n : Nat) : Nat.gcd m n = run (m+1) m n (Nat.lt_succ_self _) := by
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  apply agree

theorem zeroGcd : oldType% Nat.gcd_zero_left := by
  intro m
  delta Nat.gcd
  rfl

theorem succGcd : oldType% Nat.gcd_succ := by
  intro m n
  rw [runGcd,runGcd]
  rw [unfoldRun _ _ _ _ (Nat.succ_ne_zero _)]
  exact agree _ _ _ _ _ _

theorem unitGcd : oldType% Nat.gcd_one_right := by
  intro n
  cases n with
  | zero => exact zeroGcd _
  | succ n =>
    rw [succGcd]
    cases n with
    | zero => rfl
    | succ n =>
      change Nat.gcd 1 (n+2) = 1
      rw [succGcd, Nat.mod_one, zeroGcd]

theorem oneCoprime : oldType% Rat.ofInt._proof_1 := fun n => unitGcd n.natAbs

theorem successor : oldType% Nat.succ_ne_zero := fun _ h => Nat.noConfusion h

end Concise.Front
