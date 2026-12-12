import NativeClosureProof

/-! Produce a checked derivation of the least closed extension. Each step
adds a missing conclusion, so at most one step per table entry is needed.
The termination bound counts entries, even for tables with duplicate heads. -/
set_option genInjectivity false
namespace Concise.NativeClosureProof

private def nextRule (xs : List Nat) : Table → Option (Nat × Nat)
  | [] => none
  | r :: rs =>
    if r.2 ∉ xs ∧ includes xs r.1 = true then some (0,r.2)
    else (nextRule xs rs).map (fun s => (s.1 + 1,s.2))

private def missing (xs : List Nat) : Table → Nat
  | [] => 0
  | r :: rs => if r.2 ∈ xs then missing xs rs else missing xs rs + 1

private theorem bounds (xs : List Nat) (a : Nat) (T : Table) :
    missing (a :: xs) T ≤ missing xs T ∧ missing xs T ≤ T.length := by
  induction T with
  | nil => simp [missing]
  | cons r rs ih =>
    simp only [missing,List.mem_cons,List.length_cons]
    split <;> split <;> grind only

private theorem scan (xs : List Nat) (T : Table) :
    match nextRule xs T with
    | none => closed T xs = true
    | some (i,a) => (∃ r, T[i]? = some r ∧ includes xs r.1 = true ∧ r.2 = a) ∧
        missing (a :: xs) T < missing xs T := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    rw [nextRule]
    by_cases h : r.2 ∉ xs ∧ includes xs r.1 = true
    · rw [if_pos h]
      refine ⟨⟨r,rfl,h.2,rfl⟩,?_⟩
      simp only [missing,List.mem_cons_self,if_true,if_neg h.1]
      exact Nat.lt_succ_of_le (bounds xs r.2 rs).1
    · rw [if_neg h]
      cases hs : nextRule xs rs with
      | none =>
        rw [hs] at ih
        change closed (r :: rs) xs = true
        change closed rs xs = true at ih
        unfold closed at *
        simp only [List.all_cons,ih,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq]
        grind only
      | some s =>
        obtain ⟨i,a⟩ := s
        rw [hs] at ih
        obtain ⟨⟨q,hq,he,ha⟩,hlt⟩ := ih
        refine ⟨⟨q,?_,he,ha⟩,?_⟩
        · exact List.getElem?_cons_succ.trans hq
        · simp only [missing,List.mem_cons]
          split <;> split <;> grind only

private def derive (T : Table) : Nat → List Nat → List Nat × Proof
  | 0, xs => (xs,[])
  | n + 1, xs =>
    match nextRule xs T with
    | none => (xs,[])
    | some (i,a) =>
      let out := derive T n (a :: xs)
      (out.1,i :: out.2)

private theorem derive_spec (T : Table) (n : Nat) (xs : List Nat) (h : missing xs T ≤ n) :
    let out := derive T n xs
    run T xs out.2 = some out.1 ∧ includes out.1 xs = true ∧
      closed T out.1 = true ∧ out.2.length ≤ n := by
  have hr (ys : List Nat) : includes ys ys = true := (includes_iff _ _).mpr fun _ hj => hj
  induction n generalizing xs with
  | zero =>
    have hs := scan xs T
    refine ⟨rfl,hr xs,?_,Nat.le_refl _⟩
    cases he : nextRule xs T with
    | none => rw [he] at hs; exact hs
    | some step =>
      obtain ⟨i,a⟩ := step
      rw [he] at hs
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h (Nat.zero_le _)) hs.2)
  | succ n ih =>
    have hs := scan xs T
    intro out
    dsimp only [out]
    rw [derive]
    cases he : nextRule xs T with
    | none =>
      rw [he] at hs
      exact ⟨rfl,hr xs,hs,Nat.zero_le _⟩
    | some step =>
      obtain ⟨i,a⟩ := step
      rw [he] at hs
      obtain ⟨⟨r,hq,hp,rfl⟩,hlt⟩ := hs
      obtain ⟨he',hi,hc,hn⟩ := ih (r.2 :: xs) (by omega)
      refine ⟨?_,(includes_iff _ _).mpr ?_,hc,Nat.succ_le_succ hn⟩
      · change run T xs (i :: (derive T n (r.2 :: xs)).2) = _
        simpa [run,hq,hp] using he'
      · exact fun j hj => (includes_iff _ _).mp hi j (List.mem_cons_of_mem _ hj)

/-- Derive every reachable fact in table order, stopping when no rule adds a fact. -/
def saturate (T : Table) (xs : List Nat) : Question × Proof :=
  let out := derive T T.length xs
  ((xs,out.1),out.2)

theorem premise_eq (T : Table) (xs : List Nat) : (saturate T xs).1.1 = xs := rfl

theorem replay (T : Table) (xs : List Nat) :
    run T xs (saturate T xs).2 = some (saturate T xs).1.2 :=
  (derive_spec T T.length xs (bounds xs 0 T).2).1

theorem proof_length (T : Table) (xs : List Nat) : (saturate T xs).2.length ≤ T.length :=
  (derive_spec T T.length xs (bounds xs 0 T).2).2.2.2

theorem synthesized (T : Table) (xs : List Nat) :
    complete T (saturate T xs).1 (saturate T xs).2 = true := by
  obtain ⟨_,hi,hc,_⟩ := derive_spec T T.length xs (bounds xs 0 T).2
  unfold complete check
  rw [premise_eq,replay]
  exact (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨(includes_iff _ _).mpr fun _ hj => hj,hi⟩,hc⟩

theorem saturated_iff (T : Table) (xs : List Nat) (i : Nat) :
    i ∈ (saturate T xs).1.2 ↔ ∀ V, Models V T → Holds V xs → V i :=
  least (synthesized T xs) i

/-- A single generated proof decides every list of goals over the same premises. -/
theorem check_saturated_iff (T : Table) (q : Question) :
    check T q (saturate T q.1).2 = true ↔ Entails T q := by
  refine ⟨sound,fun h => ?_⟩
  unfold check
  rw [replay]
  exact (includes_iff _ _).mpr fun i hi =>
    (saturated_iff _ _ _).mpr (fun V hv hx => h V hv hx i hi)

end Concise.NativeClosureProof
