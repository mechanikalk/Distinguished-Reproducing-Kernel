import PrimeTraceDescent
import PrimeTraceBranchWork

/-!
# Uniform work cap for automatic one-child descent

The schedule allows both neighbours, a repeated split of the predecessor,
and both extension attempts, even when the first succeeds. A separate
charge covers gcd calls and other list-entry arithmetic. This is an
operation model. It does not count the unbounded seed search.
-/

namespace CompactDualSpectrum

/-- Charge two trial sweeps of both neighbours, two additional lists of
return checks, and 16 cubic units per bit for each of the four lists.
The latter allowance covers the quotient and gcd work (at most four
gcds per factor, plus the two half checks per list). -/
def traceNodeWork (n : ℕ) : ℕ :=
  let s := traceSmallSplit n
  let L := aksBits (n+2)
  let extra := if 1 < s.2 ∧ s.2 < n ∧ s.1.length + 1 ≤ L then
    traceIndicesProducts n (n-1) [s.2] +
    traceIndicesProducts n (n-1) (s.2 :: s.1)
    else 0
  2 * traceBranchWork n + extra * L^2 + 64 * L * L^3

theorem traceNodeWork_le {n : ℕ} (hn : 5 ≤ n) :
    traceNodeWork n ≤ 142 * aksBits (n+2)^4 := by
  have hb := traceBranchWork_le n
  have hprod := (traceSmallSplit_spec (show 1 < n by omega)).2.1
  change (traceSmallSplit n).1.prod * (traceSmallSplit n).2 = n-1 at hprod
  simp only [traceNodeWork]
  split
  · next h =>
    have h1 := traceIndicesProducts_le (n := n) (qs := [(traceSmallSplit n).2])
      (show n-1 ≤ n+2 by omega) (by simp; omega) (by simp; omega)
    have h2 := traceIndicesProducts_le (n := n)
      (qs := (traceSmallSplit n).2 :: (traceSmallSplit n).1)
      (show n-1 ≤ n+2 by omega) (by rw [List.prod_cons, mul_comm, hprod]; omega) h.2.2
    have h3 := Nat.mul_le_mul_right (aksBits (n+2) ^ 2) (Nat.add_le_add h1 h2)
    linarith
  · linarith

/-- Charge a child whenever the preliminary size checks permit continuing,
even when the parent's arithmetic checks fail. -/
def traceDescendWork : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n < 5 then 1 else
    traceNodeWork n + if (traceSmallSplit n).2 < n then
      traceDescendWork fuel (traceSmallSplit n).2 else 0

theorem traceDescendWork_le (fuel n : ℕ) :
    traceDescendWork fuel n ≤ fuel * (142 * aksBits (n+2)^4) := by
  induction fuel generalizing n with
  | zero => simp [traceDescendWork]
  | succ fuel ih =>
    rw [traceDescendWork, Nat.succ_mul, add_comm (fuel * _)]
    split
    · have : 0 < aksBits (n+2) := Nat.succ_pos _
      exact Nat.succ_le_of_lt (by positivity)
    · next hn =>
      apply Nat.add_le_add (traceNodeWork_le (by omega))
      split
      · next hs =>
        refine (ih _).trans ?_
        have hl : aksBits ((traceSmallSplit n).2 + 2) ≤ aksBits (n+2) :=
          Nat.succ_le_succ ((Nat.le_log2 (by omega : n+2 ≠ 0)).mpr
            ((Nat.log2_self_le (by omega : (traceSmallSplit n).2 + 2 ≠ 0)).trans (by omega)))
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      · exact Nat.zero_le _

def traceAutoWork (n : ℕ) : ℕ := traceDescendWork (aksBits n) n

/-- Applies to all inputs, including rejected or unresolved ones. -/
theorem traceAutoWork_le (n : ℕ) :
    traceAutoWork n ≤ 142 * aksBits (n+2)^5 := by
  have hl : aksBits n ≤ aksBits (n+2) := by
    apply Nat.succ_le_succ
    by_cases h : n = 0
    · subst n; decide
    exact (Nat.le_log2 (by omega : n+2 ≠ 0)).mpr ((Nat.log2_self_le h).trans (by omega))
  exact (traceDescendWork_le _ _).trans
    ((Nat.mul_le_mul_right _ hl).trans (le_of_eq (by ring)))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceNodeWork_le
#print axioms CompactDualSpectrum.traceDescendWork_le
#print axioms CompactDualSpectrum.traceAutoWork_le
