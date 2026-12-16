import NativePositiveCompile

/-! The existing table covers exactly its first twenty addresses.
Appending a rule supported by all preceding addresses preserves that
coverage and keeps every conclusion out of its own premise list. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Table)

def Before : Nat → List Nat
  | 0 => []
  | .succ n => n :: Before n

theorem before_iff {n j : Nat} : j ∈ Before n ↔ j<n := by
  induction n with
  | zero =>
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_lt_zero j h)⟩
  | succ n ih =>
    constructor
    · intro h
      change j ∈ n :: Before n at h
      cases h with
      | head => exact Nat.lt_succ_self _
      | tail _ t => exact Nat.lt_succ_of_lt (ih.mp t)
    · intro h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
      · subst j
        exact .head _
      · exact .tail _ (ih.mpr lt)

structure Indexed (T : Table) (k : Nat) : Prop where
  bound : ∀ r, r ∈ T → r.2 < k
  inputs : ∀ r, r ∈ T → ∀ n, n ∈ r.1 → n<k
  proper : ∀ r, r ∈ T → r.2 ∉ r.1
  cover : ∀ n, n<k → ∃ r ∈ T, r.2=n

private theorem from_outputs {T : Table} {n : Nat} (h : n ∈ T.map Prod.snd) :
    ∃ r ∈ T, r.2=n := by
  induction T with
  | nil => cases h
  | cons a T ih =>
    change n ∈ a.2 :: T.map Prod.snd at h
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ t =>
      obtain ⟨r,hr,eq⟩ := ih t
      exact ⟨r,.tail _ hr,eq⟩

private theorem extended_bounds (r : Rule) (hr : r ∈ extended) :
    r.2 < 20 ∧ ∀ n, n ∈ r.1 → n<20 := by
  have inside (ns : List Nat) (check : LocalCheck.includes (Before 20) ns=true) :
      ∀ j, j ∈ ns → j<20 :=
    fun _ hj => before_iff.mp (LocalCheck.includes_iff.mp check _ hj)
  unfold extended rules extra at hr
  repeat' (cases hr <;> first | exact ⟨by decide,inside _ rfl⟩ | rename_i hr)

theorem extended_indexed : Indexed extended 20 := by
  refine ⟨fun r hr => (extended_bounds r hr).1,fun r hr => (extended_bounds r hr).2,
    extended_proper,?_⟩
  have covers : LocalCheck.includes (extended.map Prod.snd) (Before 20)=true := rfl
  exact fun n hn => from_outputs (LocalCheck.includes_iff.mp covers n (before_iff.mpr hn))

theorem split_table {T : Table} {r a : Rule} (h : r ∈ T ++ [a]) : r ∈ T ∨ r=a := by
  induction T with
  | nil =>
    change r ∈ [a] at h
    cases h with
    | head => exact .inr rfl
    | tail _ t => cases t
  | cons b T ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ t => exact (ih t).elim (fun g => .inl (.tail _ g)) Or.inr

theorem Indexed.next {T : Table} {k : Nat} (h : Indexed T k) :
    Indexed (T ++ [(Before k,k)]) k.succ := by
  constructor
  · intro r hr
    rcases split_table hr with g|rfl
    · exact Nat.lt_succ_of_lt (h.bound r g)
    · exact Nat.lt_succ_self k
  · intro r hr n hn
    rcases split_table hr with g|rfl
    · exact Nat.lt_succ_of_lt (h.inputs r g n hn)
    · exact Nat.lt_succ_of_lt (before_iff.mp hn)
  · intro r hr
    rcases split_table hr with g|rfl
    · exact h.proper r g
    · exact fun t => Nat.lt_irrefl k (before_iff.mp t)
  · intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with eq|lt
    · exact ⟨(Before k,k),List.mem_append_right T (.head _),eq.symm⟩
    · obtain ⟨r,hr,he⟩ := h.cover n lt
      exact ⟨r,List.mem_append_left _ hr,he⟩

#print axioms Before
#print axioms before_iff
#print axioms Indexed
#print axioms extended_indexed
#print axioms split_table
#print axioms Indexed.next
end Concise.NativeIncidenceDiagram.LocalBook
