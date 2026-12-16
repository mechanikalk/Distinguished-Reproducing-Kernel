namespace Concise.ConstructiveScope

/-- Scan the first n tests. If none succeeds, return n.
    In a successful search the index stays at the earliest success. -/
def scSeek (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := scSeek b n
    if b i = true then i else n+1

def scTurn (b : Nat → Bool) (n : Nat) := scSeek b n.succ

def scIter (b : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => scTurn b (scIter b x k)

def scLeast (b : Nat → Bool) (m : Nat) :=
  b m = true ∧ ∀ j, b j = true → m ≤ j

theorem scLeast_unique {b : Nat → Bool} {i j : Nat} (h : scLeast b i) (g : scLeast b j) :
    i = j := Nat.le_antisymm (h.2 j g.1) (g.2 i h.1)

theorem scSeek_cases (b : Nat → Bool) (n : Nat) :
    (scSeek b n = n ∧ ∀ j, b j = true → n ≤ j) ∨
    (scSeek b n < n ∧ scLeast b (scSeek b n)) := by
  induction n with
  | zero => exact .inl ⟨rfl,fun j _ => Nat.zero_le j⟩
  | succ n ih =>
    have step : scSeek b n.succ = if b (scSeek b n) = true then scSeek b n else n.succ := rfl
    rw [step]
    rcases ih with ⟨eq,prior⟩|⟨lt,least⟩
    · rw [eq]
      by_cases t : b n = true
      · rw [if_pos t]
        exact .inr ⟨Nat.lt_succ_self n,t,prior⟩
      rw [if_neg t]
      left
      refine ⟨rfl,?_⟩
      intro j yes
      rcases Nat.eq_or_lt_of_le (prior j yes) with e|l
      · exact False.elim (t (e.symm ▸ yes))
      exact l
    rw [if_pos least.1]
    exact .inr ⟨Nat.lt_succ_of_lt lt,least⟩

theorem scTurn_cases (b : Nat → Bool) (n : Nat) :
    (scTurn b n = n.succ ∧ ∀ j, b j = true → n.succ ≤ j) ∨
    (scTurn b n ≤ n ∧ scLeast b (scTurn b n)) := by
  rcases scSeek_cases b n.succ with h|⟨l,m⟩
  · exact .inl h
  exact .inr ⟨Nat.le_of_lt_succ l,m⟩

theorem scTurn_hit {b : Nat → Bool} {n : Nat} (h : b n = true) : scLeast b (scTurn b n) := by
  rcases scTurn_cases b n with ⟨_,g⟩|⟨_,m⟩
  · exact False.elim (Nat.not_succ_le_self n (g n h))
  exact m

theorem scTurn_fixed (b : Nat → Bool) (n : Nat) : scTurn b n = n ↔ scLeast b n := by
  constructor
  · intro f
    rcases scTurn_cases b n with ⟨e,_⟩|⟨_,m⟩
    · exact False.elim (Nat.succ_ne_self n (e.symm.trans f))
    exact f ▸ m
  exact fun m => scLeast_unique (scTurn_hit m.1) m

/-- The same bound on the number of iterations works from every start.
    A step either advances by one or lands at the minimum. -/
theorem scTurn_converges {b : Nat → Bool} {m : Nat} (h : scLeast b m) (x : Nat) :
    scIter b x m.succ = m := by
  have inv : ∀ k, k ≤ scIter b x k ∨ scIter b x k = m := by
    intro k
    induction k with
    | zero => exact .inl (Nat.zero_le _)
    | succ k ih =>
      change k.succ ≤ scTurn b (scIter b x k) ∨ scTurn b (scIter b x k) = m
      rcases ih with l|e
      · rcases scTurn_cases b (scIter b x k) with ⟨a,_⟩|⟨_,s⟩
        · exact .inl (a.symm ▸ Nat.succ_le_succ l)
        exact .inr (scLeast_unique s h)
      exact .inr ((congrArg (scTurn b) e).trans ((scTurn_fixed b m).mpr h))
  change scTurn b (scIter b x m) = m
  rcases inv m with l|e
  · rcases scTurn_cases b (scIter b x m) with ⟨_,ahead⟩|⟨_,s⟩
    · exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (ahead m h.1) l))
    exact scLeast_unique s h
  exact (congrArg (scTurn b) e).trans ((scTurn_fixed b m).mpr h)

theorem scTurn_none (b : Nat → Bool) :
    (¬ ∃ j, b j = true) ↔ ∀ n, scTurn b n = n.succ := by
  constructor
  · intro no n
    rcases scTurn_cases b n with ⟨e,_⟩|⟨_,m⟩
    · exact e
    exact False.elim (no ⟨_,m.1⟩)
  rintro shift ⟨j,t⟩
  have fixed := (scTurn_fixed b _).mpr (scTurn_hit t)
  exact Nat.succ_ne_self _ ((shift _).symm.trans fixed)

end Concise.ConstructiveScope
