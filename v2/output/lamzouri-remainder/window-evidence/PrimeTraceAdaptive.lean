import PrimeTraceCascade
import PrimeTraceCascadeBudget
import PrimeTraceLarge
import PrimeTraceDiscoveryWork

/-!
# Recursive harmonic testing with no supplied data

Write n−1 = m q where all factors of m were extracted in the trial
budget. For prime q > √n it suffices to find one witness at the index
m. Its probe limit depends on the bits of m. When q ≤ √n a full joint
order search at the parent leaves enough budget for the shorter child.
The result includes the modeled work of the visited levels.
-/

namespace CompactDualSpectrum

theorem trace_odd_split {n : ℕ} (hn : 5 ≤ n) (ho : n % 2 ≠ 0) :
    2 ≤ (traceSmallSplit n).1.prod ∧ 1 ≤ (traceSmallSplit n).2 ∧
    (traceSmallSplit n).2 % 2 ≠ 0 := by
  obtain ⟨_, he, clean⟩ := traceSmallSplit_spec (by omega : 1 < n)
  unfold traceSmallFactors at he
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
  have hb : 2 ≤ aksBits n ^ 2 := by unfold aksBits; nlinarith
  have h2 := clean 2 le_rfl hb
  have hd : 2 ∣ (traceSmallSplit n).1.prod * (traceSmallSplit n).2 := by rw [he]; omega
  have hp : 0 < (traceSmallSplit n).1.prod := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    omega
  exact ⟨Nat.le_of_dvd hp ((Nat.prime_two.dvd_mul.mp hd).resolve_right h2),
    by omega, by omega⟩

/-- The pair contains an answer and its operation charge. The special
large-component case never calls the multi-seed order sweep. -/
def traceAtNode (n m q : ℕ) (qs : List ℕ) : Bool × ℕ :=
  if n.sqrt < q then
    let p := traceLargeResult n m q
    (p.1, p.2 * traceLargePairProducts n q * aksBits n ^ 2)
  else
    let s := traceDiscovery n qs
    (s.accepts, (s.probes + 3*qs.length*s.scans)*(2*n.log2+1)*aksBits n^2)

theorem traceAtNode_spec {n m q : ℕ} {qs : List ℕ} (hn : 5 ≤ n)
    (he : m*q = n-1) (hprod : qs.prod = n-1) (hq : ∀ a ∈ qs, Nat.Prime a)
    (hpr : q = 1 ∨ q.Prime) :
    (traceAtNode n m q qs).1 = traceDiscover n qs ∧
    2 * aksBits n ^ 4 + (traceAtNode n m q qs).2 ≤ traceNodeBudget n m q := by
  unfold traceAtNode traceNodeBudget
  split
  · next hl =>
    have hp := hpr.resolve_left (by
      have h2 : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      omega)
    have hh := (traceLarge_iff hn he hp hl).trans (traceDiscover_iff hn hprod hq).symm
    exact ⟨Bool.eq_iff_iff.mpr hh, Nat.add_le_add_left (traceLargeWork_le ..) _⟩
  · exact ⟨rfl, Nat.add_le_add_left (traceDiscovery_work (by omega) hprod hq).2 _⟩

/-- One recursive child at most. A child that is composite or unresolved
does not justify a conclusion about its parent. -/
def traceAdaptiveAux : ℕ → ℕ → Option Bool × ℕ
  | 0, _ => (none, 0)
  | fuel+1, n =>
    if n < 5 then (some (decide (n = 2 ∨ n = 3)), 1)
    else if n % 2 = 0 then (some false, 1)
    else
      let s := traceSmallSplit n
      let trial := 2 * aksBits n ^ 4
      if s.2 = 1 then
        let w := traceAtNode n s.1.prod s.2 s.1
        (some w.1, trial + w.2)
      else
        let child := traceAdaptiveAux fuel s.2
        if child.1 = some true then
          let w := traceAtNode n s.1.prod s.2 (s.2 :: s.1)
          (some w.1, trial + w.2 + child.2)
        else (none, trial + child.2)

theorem traceAdaptiveAux_spec (fuel n : ℕ) :
    ((n % 2 ≠ 0 → (traceAdaptiveAux fuel n).1 = traceCascadeAux fuel n) ∧
      (traceAdaptiveAux fuel n).2 ≤ 200000 * aksBits n ^ 5) := by
  induction fuel generalizing n with
  | zero => simp [traceAdaptiveAux, traceCascadeAux]
  | succ fuel ih =>
    have hone : 1 ≤ 200000 * aksBits n ^ 5 := by
      unfold aksBits
      exact Nat.succ_le_of_lt (by positivity)
    rw [traceAdaptiveAux, traceCascadeAux]
    by_cases h : n < 5
    · simp only [if_pos h]; exact ⟨fun _ => trivial, hone⟩
    rw [if_neg h, if_neg h]
    by_cases hev : n % 2 = 0
    · rw [if_pos hev]; exact ⟨fun he => (he hev).elim, hone⟩
    rw [if_neg hev]
    have hn : 5 ≤ n := by omega
    obtain ⟨hm,hu,ho⟩ := trace_odd_split hn hev
    obtain ⟨hs,he,_⟩ := traceSmallSplit_spec (by omega : 1 < n)
    unfold traceSmallFactors at hs he
    have hq := fun q hq => (hs q hq).1
    have hcost := traceNodeBudget_le hn hm hu he
    obtain ⟨heq,hchild⟩ := ih (traceSmallSplit n).2
    have heq' := heq ho
    dsimp only
    by_cases hu1 : (traceSmallSplit n).2 = 1
    · have hp := he
      rw [hu1, mul_one] at hp
      obtain ⟨hw,hb⟩ := traceAtNode_spec hn he hp hq (Or.inl hu1)
      simp only [if_pos hu1, hw]
      exact ⟨fun _ => trivial, hb.trans ((Nat.le_add_right _ _).trans hcost)⟩
    rw [if_neg hu1, if_neg hu1, heq']
    split
    · next hit =>
      have hp : (traceSmallSplit n).2.Prime := (traceCascadeAux_iff.mp hit).2.mp rfl
      have hprod : ((traceSmallSplit n).2 :: (traceSmallSplit n).1).prod = n-1 := by
        rw [List.prod_cons, mul_comm, he]
      obtain ⟨hw,hb⟩ := traceAtNode_spec hn he hprod (List.forall_mem_cons.mpr ⟨hp,hq⟩)
        (Or.inr hp)
      simp only [hw]
      exact ⟨fun _ => trivial, (Nat.add_le_add hb hchild).trans hcost⟩
    · exact ⟨fun _ => rfl, (Nat.add_le_add (Nat.le_add_right _ _) hchild).trans hcost⟩

def traceAdaptive (n : ℕ) : Option Bool × ℕ := traceAdaptiveAux (aksBits n) n

theorem traceAdaptive_work (n : ℕ) :
    (traceAdaptive n).2 ≤ 200000 * aksBits n ^ 5 :=
  (traceAdaptiveAux_spec _ _).2

theorem traceAdaptive_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (traceAdaptive n).1 = traceCascade n := (traceAdaptiveAux_spec _ _).1 h

theorem traceAdaptive_sound {n : ℕ} {b : Bool} (h : (traceAdaptive n).1 = some b) :
    b = true ↔ n.Prime := by
  by_cases ho : n % 2 = 0
  · rw [traceAdaptive, aksBits, traceAdaptiveAux] at h
    split at h
    · next hlt =>
      obtain rfl := Option.some.inj h
      interval_cases n <;> decide
    · next hlt =>

      obtain rfl := Option.some.inj h
      have hc : ¬ n.Prime := by
        intro hp
        have := hp.eq_two_or_odd
        omega
      simp [hc]
  · rw [traceAdaptive_odd ho] at h
    exact traceCascade_sound h

theorem traceAdaptive_prime_iff {n : ℕ} (hp : n.Prime) (hn : 5 ≤ n) :
    (traceAdaptive n).1 = some true ↔ TraceCascadeChain n := by
  have := hp.eq_two_or_odd
  rw [traceAdaptive_odd (by omega), traceCascade_prime_chain_iff hp]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_odd_split
#print axioms CompactDualSpectrum.traceAtNode_spec
#print axioms CompactDualSpectrum.traceAdaptiveAux_spec
#print axioms CompactDualSpectrum.traceAdaptive_work
#print axioms CompactDualSpectrum.traceAdaptive_odd
#print axioms CompactDualSpectrum.traceAdaptive_sound
#print axioms CompactDualSpectrum.traceAdaptive_prime_iff
