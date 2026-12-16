namespace Concise.Front

universe u_1 u_2

theorem memberStep {A : Type u_1} {a b : A} {l : List A} :
    a ∈ b::l ↔ a=b ∨ a∈l := by
  constructor
  · intro h
    cases h with
    | head => exact .inl rfl
    | tail _ h => exact .inr h
  · rintro (e | h)
    · subst b; exact .head _
    · exact .tail _ h

theorem permSubset : oldType% List.Perm.subset := by
  intro A l r p
  induction p with
  | nil => exact fun {_} h => h
  | cons a _ ih =>
    intro b h
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (ih h)
  | swap a b l =>
    intro x h
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ h =>
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (.tail _ h)
  | trans _ _ i j => exact fun {_} h => j (i h)

theorem permMem : oldType% List.Perm.mem_iff := by
  intro A a l r p
  exact ⟨fun h => permSubset p h,fun h => permSubset p.symm h⟩

theorem pairForward {A : Type u_1} {R : A → A → Prop}
    (s : ∀ {x y}, R x y → R y x) {l r : List A} (p : l.Perm r)
    (h : l.Pairwise R) : r.Pairwise R := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨t,u⟩ := List.pairwise_cons.mp h
    exact .cons (fun b w => t b (permSubset p.symm w)) (ih u)
  | swap x y l =>
    obtain ⟨t,u⟩ := List.pairwise_cons.mp h
    obtain ⟨a,b⟩ := List.pairwise_cons.mp u
    constructor
    · intro z k
      cases k with
      | head => exact s (t _ (.head _))
      | tail _ w => exact a z w
    · exact .cons (fun z w => t z (.tail _ w)) b
  | trans _ _ i j => exact j (i h)

theorem permPairs : oldType% List.Perm.pairwise_iff := by
  intro A R s l r p
  exact ⟨pairForward s p,pairForward s p.symm⟩

theorem permUnique : oldType% List.Perm.nodup_iff := by
  intro A l r p
  exact permPairs (R:=fun a b : A => a ≠ b) (fun h => Ne.symm h) p

theorem permMap : oldType% List.Perm.map := by
  intro A B f l r p
  exact mappingPerm f p

theorem permLength : oldType% List.Perm.length_eq := by
  intro A l r h
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap _ _ _ => rfl
  | trans _ _ i j => exact i.trans j

theorem permEmpty : oldType% List.Perm.eq_nil := by
  intro A l h
  cases l with
  | nil => rfl
  | cons a l => exact (Nat.noConfusion (permLength h))

theorem emptyPerm : oldType% List.Perm.nil_eq := by
  intro A l h
  exact (permEmpty h.symm).symm

theorem permFold : oldType% List.Perm.foldl_eq := by
  intro A B f l r m h
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _
  | swap x y l => exact fun b => congrArg (fun z => List.foldl f z l) (m.right_comm b y x)
  | trans _ _ i j => exact fun b => (i b).trans (j b)

end Concise.Front
