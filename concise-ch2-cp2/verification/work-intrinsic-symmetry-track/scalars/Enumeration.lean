namespace Concise.Front

universe u_1

theorem unroll {n i : Nat} {A : Type u_1} (f : Fin (n+1) → A → A)
    (x : A) (h : i+1 ≤ n+1) :
    Fin.foldr.loop (n+1) f (i+1) h x =
      f 0 (Fin.foldr.loop n (fun j => f j.succ) i (Nat.le_of_succ_le_succ h) x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (f ⟨i+1,h⟩ x) (Nat.le_of_lt h)

theorem enumerateSucc {n : Nat} {A : Type u_1} (f : Fin (n+1) → A) :
    List.ofFn f = f 0 :: List.ofFn (fun i => f i.succ) :=
  unroll (i:=n) (fun i l => f i :: l) [] (Nat.le_refl (n+1))

theorem enumerateRange {A : Type u_1} {n : Nat} (f : Fin n → A)
    (a : A) : a ∈ List.ofFn f ↔ ∃ i, f i = a := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i,_⟩; exact Fin.elim0 i
  | succ n ih =>
    rw [enumerateSucc]
    constructor
    · intro h
      cases h with
      | head => exact ⟨0,rfl⟩
      | tail _ h =>
        obtain ⟨i,e⟩ := (ih (fun j => f j.succ)).mp h
        exact ⟨i.succ,e⟩
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact List.Mem.head _
      | succ i => exact List.Mem.tail _ ((ih (fun j => f j.succ)).mpr ⟨i,rfl⟩)

theorem enumerateNodup {A : Type u_1} {n : Nat} (f : Fin n → A)
    (inj : Function.Injective f) : (List.ofFn f).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [enumerateSucc]
    constructor
    · intro y h e
      obtain ⟨i,q⟩ := (enumerateRange (fun j => f j.succ) y).mp h
      exact Fin.succ_ne_zero i (inj (q.trans e.symm))
    · apply ih
      exact fun _ _ h => Fin.succ_inj.mp (inj h)

theorem allFiniteIndices : oldType% List.mem_finRange := fun {n} i =>
  (enumerateRange (fun j : Fin n => j) i).mpr ⟨i,rfl⟩

theorem noRepeatedIndices : oldType% List.nodup_finRange :=
  fun _ => enumerateNodup _ (fun _ _ h => h)

end Concise.Front
