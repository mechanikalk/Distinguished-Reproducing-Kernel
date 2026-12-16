import ProbeDirection

/- A three-way interval search. Each digit refines the preceding word on
the right, so a comparison of the two endpoints suffices at each node. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
namespace Probes

def child (w : List Nat) (u : Fr) (k : Nat) : Prop :=
  spans (walk w (step k lo)) (walk w (step k hi)) u

def child_dec (w : List Nat) (u : Fr) (k : Nat) : Decidable (child w u k) := by
  unfold child spans Fr.le
  infer_instance

def digit (w : List Nat) (u : Fr) : Nat :=
  letI : Decidable (child w u 0) := child_dec w u 0
  letI : Decidable (child w u 1) := child_dec w u 1
  if child w u 0 then 0 else if child w u 1 then 1 else 2

def search (u : Fr) (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun _ w => w ++ [digit w u]) n

theorem walk_snoc (w : List Nat) (k : Nat) (a : Fr) :
    walk (w ++ [k]) a = walk w (step k a) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (step b) ih

theorem search_next (u : Fr) (n : Nat) :
    search u (n + 1) = search u n ++ [digit (search u n) u] := rfl

theorem snoc_length (w : List Nat) (k : Nat) : (w ++ [k]).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg Nat.succ ih

theorem search_length (u : Fr) (n : Nat) : (search u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [search_next, snoc_length, ih]

theorem digit_lt (w : List Nat) (u : Fr) : digit w u < 3 := by
  unfold digit
  split
  · exact Nat.succ_pos _
  split
  · exact Nat.le_succ _
  exact Nat.le_refl _

theorem snoc_digits {w : List Nat} {d : Nat}
    (hw : ∀ k, k ∈ w → k < 3) (hd : d < 3) : ∀ k, k ∈ w ++ [d] → k < 3 := by
  induction w with
  | nil =>
    intro k hk
    cases hk with
    | head => exact hd
    | tail _ h => cases h
  | cons a w ih =>
    intro k hk
    cases hk with
    | head => exact hw a (.head _)
    | tail _ h => exact ih (fun j hj => hw j (.tail _ hj)) k h

theorem search_digits (u : Fr) (n : Nat) : ∀ k, k ∈ search u n → k < 3 := by
  induction n with
  | zero => intro k hk; cases hk
  | succ n ih => exact snoc_digits ih (digit_lt _ _)

theorem ordered_span {a b u : Fr} (ab : a.le b) (g : spans a b u) : a.le u ∧ u.le b := by
  rcases g with h | ⟨bu, ua⟩
  · exact h
  exact ⟨Fr.trans ab bu, Fr.trans ua ab⟩

/- The outside endpoints cover lo and hi, and both neighboring pairs
overlap. The same endpoint comparisons work for either direction. -/
theorem search_edges (w : List Nat) (R : Fr → Fr → Prop)
    (map : ∀ {a b : Fr}, b.le one → a.le b → R (walk w a) (walk w b)) :
    R (walk w lo) (walk w hi) ∧
    R (walk w (step 2 hi)) (walk w lo) ∧
    R (walk w (step 1 hi)) (walk w (step 2 lo)) ∧
    R (walk w (step 0 hi)) (walk w (step 1 lo)) ∧
    R (walk w hi) (walk w (step 0 lo)) :=
  ⟨map (by unfold Fr.le; decide) (by unfold Fr.le; decide),
   map (by unfold Fr.le; decide) (by unfold Fr.le; decide),
   map (by unfold Fr.le; decide) (by unfold Fr.le; decide),
   map (by unfold Fr.le; decide) (by unfold Fr.le; decide),
   map (by unfold Fr.le; decide) (by unfold Fr.le; decide)⟩

theorem child_cover (w : List Nat) (u : Fr) (g : spans (walk w lo) (walk w hi) u) :
    child w u 0 ∨ child w u 1 ∨ child w u 2 := by
  rcases walk_direction w with inc | dec
  · obtain ⟨lh, l2, h12, h01, h0⟩ := search_edges w Fr.le inc
    have s := ordered_span lh g
    rcases Fr.total (walk w (step 0 hi)) u with p | p
    · exact .inl (.inr ⟨p, Fr.trans s.2 h0⟩)
    rcases Fr.total (walk w (step 1 hi)) u with q | q
    · exact .inr (.inl (.inr ⟨q, Fr.trans p h01⟩))
    exact .inr (.inr (.inr ⟨Fr.trans l2 s.1, Fr.trans q h12⟩))
  obtain ⟨hl, l2, h12, h01, h0⟩ := search_edges w (fun a b => b.le a) dec
  have s : (walk w hi).le u ∧ u.le (walk w lo) := ordered_span hl (g.elim Or.inr Or.inl)
  rcases Fr.total u (walk w (step 0 hi)) with p | p
  · exact .inl (.inl ⟨Fr.trans h0 s.1, p⟩)
  rcases Fr.total u (walk w (step 1 hi)) with q | q
  · exact .inr (.inl (.inl ⟨Fr.trans h01 p, q⟩))
  exact .inr (.inr (.inl ⟨Fr.trans h12 q, Fr.trans s.2 l2⟩))

theorem digit_ok (w : List Nat) (u : Fr) (g : spans (walk w lo) (walk w hi) u) :
    child w u (digit w u) := by
  have cover := child_cover w u g
  unfold digit
  split
  · assumption
  next no0 =>
    split
    · assumption
    next no1 => exact (cover.resolve_left no0).resolve_left no1

theorem search_spans {u : Fr} (hu : inside u) (n : Nat) :
    spans (walk (search u n) lo) (walk (search u n) hi) u := by
  induction n with
  | zero => exact .inl hu
  | succ n ih =>
    rw [search_next, walk_snoc, walk_snoc]
    exact digit_ok _ _ ih

theorem search_exists {u : Fr} (hu : inside u) (n : Nat) :
    ∃ w : List Nat, w.length = n ∧ spans (walk w lo) (walk w hi) u :=
  ⟨search u n, search_length u n, search_spans hu n⟩

#print axioms child
#print axioms child_dec
#print axioms digit
#print axioms search
#print axioms walk_snoc
#print axioms search_next
#print axioms snoc_length
#print axioms search_length
#print axioms digit_lt
#print axioms snoc_digits
#print axioms search_digits
#print axioms ordered_span
#print axioms search_edges
#print axioms child_cover
#print axioms digit_ok
#print axioms search_spans
#print axioms search_exists

end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
