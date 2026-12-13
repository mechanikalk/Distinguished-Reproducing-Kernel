import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Frobenius periods and lifts in the conductor filtration

At level r the linearized module has length 2(r−1) over its ramified
coefficient ring. For an element of valuation j the conductor h is the
remaining length. A zero class is assigned conductor zero.

The geometric input is a test of returns at the powers 3^k. The minimal
period and the classification of *all* return times below use only this
test. In particular, a power of three is not assumed to be minimal.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

open Function

def conductor (r j : ℕ) : ℕ := 2*(r-1)-j

/-- Valuations of λ^(3^k)−1, measured in units of the uniformizer. -/
def threshold (k : ℕ) : ℕ := if k = 0 then 1 else 2*k+5

def periodExponent (h : ℕ) : ℕ := if h ≤ 1 then 0 else max 1 ((h-4)/2)

def period (h : ℕ) : ℕ := 3^periodExponent h

theorem threshold_iff (h k : ℕ) : h ≤ threshold k ↔ periodExponent h ≤ k := by
  unfold threshold periodExponent
  split_ifs <;> omega

theorem period_formula (h : ℕ) :
    period h = if h ≤ 1 then 1 else if h ≤ 7 then 3 else 3^((h-5+1)/2) := by
  unfold period periodExponent
  split_ifs
  · rfl
  · rw [show max 1 ((h-4)/2) = 1 by omega, pow_one]
  · rw [show max 1 ((h-4)/2) = (h-5+1)/2 by omega]

variable {X Y : Type*} {F : X → X} {x : X} {h : ℕ}

def PowerReturns (F : X → X) (x : X) (h : ℕ) : Prop :=
  ∀ k : ℕ, IsPeriodicPt F (3^k) x ↔ h ≤ threshold k

theorem powerReturns_of_valuation (r j : ℕ)
    (hval : ∀ k : ℕ, IsPeriodicPt F (3^k) x ↔ 2*(r-1) ≤ j+threshold k) :
    PowerReturns F x (conductor r j) := by
  intro k
  rw [hval, conductor]
  omega

/-- The period divides a returning power of three. Thus it is itself
a power of three, and the threshold test determines its exponent. -/
theorem PowerReturns.minimal (H : PowerReturns F x h) :
    minimalPeriod F x = period h := by
  have hp : IsPeriodicPt F (3^periodExponent h) x :=
    (H _).mpr ((threshold_iff _ _).mpr le_rfl)
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hp.minimalPeriod_dvd
  have hm := isPeriodicPt_minimalPeriod F x
  rw [he] at hm
  have hle := (threshold_iff h k).mp ((H k).mp hm)
  rw [he, le_antisymm hk hle, period]

theorem PowerReturns.return_iff (H : PowerReturns F x h) (n : ℕ) :
    F^[n] x = x ↔ period h ∣ n := by
  change IsPeriodicPt F n x ↔ _
  rw [isPeriodicPt_iff_minimalPeriod_dvd, H.minimal]

/-- The largest possible conductor is attained at valuation zero. -/
theorem level_period (r : ℕ) :
    period (conductor r 0) = if r ≤ 1 then 1 else 3^(max 1 (r-3)) := by
  unfold period conductor periodExponent
  split_ifs
  · rfl
  · omega
  · omega
  · rw [show (2*(r-1)-0-4)/2 = r-3 by omega]

theorem level_period_dvd (r j : ℕ) :
    period (conductor r j) ∣ period (conductor r 0) := by
  apply pow_dvd_pow
  apply (threshold_iff _ _).mp
  have ht : conductor r 0 ≤ threshold (periodExponent (conductor r 0)) :=
    (threshold_iff _ _).mpr le_rfl
  exact le_trans (by unfold conductor; omega) ht

theorem conductor_lift {r j : ℕ} (hh : 0 < conductor r j) :
    conductor (r+1) j = conductor r j + 2 := by
  unfold conductor at *
  omega

theorem period_lift (h : ℕ) :
    period (h+2) = if 2 ≤ h ∧ h ≤ 5 then period h else 3 * period h := by
  unfold period
  split
  · rw [show periodExponent (h+2) = periodExponent h by
      unfold periodExponent; split_ifs <;> omega]
  · rw [show periodExponent (h+2) = periodExponent h + 1 by
      unfold periodExponent; split_ifs <;> omega, pow_succ']

/-- All lifts of a nonzero class keep valuation j. A conductor in the
range 2 through 5 gives a plateau, and all other nonzero conductors
give tripling. -/
theorem nonzero_lift {G : Y → Y} {y : Y} {r j : ℕ}
    (hh : 0 < conductor r j)
    (H : PowerReturns F x (conductor r j))
    (H' : PowerReturns G y (conductor (r+1) j)) :
    minimalPeriod G y = if 2 ≤ conductor r j ∧ conductor r j ≤ 5
      then minimalPeriod F x else 3 * minimalPeriod F x := by
  rw [H.minimal,H'.minimal,conductor_lift hh,period_lift]

/-- A lift of zero may also be zero or have conductor one. It has
period three precisely when it has conductor two. -/
theorem zero_lift {r j : ℕ} (hr : 1 ≤ r) (hz : conductor r j = 0)
    (H : PowerReturns F x (conductor (r+1) j)) :
    conductor (r+1) j ≤ 2 ∧
    minimalPeriod F x = if j = 2*(r-1) then 3 else 1 := by
  rw [H.minimal,period_formula]
  unfold conductor at *
  split_ifs <;> omega

/-- When there are nine lifts of each point in a nonzero orbit, and
all lifted orbits have the prescribed length, the cycle count follows. -/
theorem lift_cycle_count (h c : ℕ) (hc : c * period (h+2) = 9 * period h) :
    c = if 2 ≤ h ∧ h ≤ 5 then 9 else 3 := by
  have hp : 0 < period h := Nat.pow_pos (by decide : 0 < 3)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [period_lift] at hc
  split_ifs at hc ⊢
  · exact hc
  · rw [← mul_assoc,mul_comm c,mul_assoc] at hc
    omega

/-- After the plateau, each further level multiplies the period by three. -/
theorem stable_lifts {h : ℕ} (hh : 6 ≤ h) (s : ℕ) :
    period (h+2*s) = 3^s * period h := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show h+2*(s+1) = h+2*s+2 by omega,period_lift,if_neg (by omega),
      ih,pow_succ',mul_assoc]

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.threshold_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.period_formula
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.powerReturns_of_valuation
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.PowerReturns.minimal
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.PowerReturns.return_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.level_period
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.level_period_dvd
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.conductor_lift
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.period_lift
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.nonzero_lift
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.zero_lift
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.lift_cycle_count
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.stable_lifts
