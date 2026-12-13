import NativePositiveTable

/-! The unbounded family adds one instruction for each new address.
All of its premises lie strictly below the new output. The original
seventeen addresses still determine every supported interpretation. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Interpretation Holds)
variable {V W : Interpretation} {r : Rule}

def Listed (r : Rule) : Prop :=
  r ∈ extended ∨ ∃ n, 20 ≤ n ∧ r=(Before n,n)

def InfiniteEquation (V : Interpretation) : Prop :=
  ∀ j, V j ↔ ∃ r, Listed r ∧ r.2=j ∧ Holds V r.1

theorem listed_proper (hr : Listed r) : r.2 ∉ r.1 := by
  rcases hr with g|⟨n,_,rfl⟩
  · exact extended_proper r g
  · exact fun t => Nat.lt_irrefl n (before_iff.mp t)

theorem listed_cover (n : Nat) : ∃ r, Listed r ∧ r.2=n := by
  rcases Nat.lt_or_ge n 20 with lt|ge
  · obtain ⟨r,hr,eq⟩ := extended_indexed.cover n lt
    exact ⟨r,.inl hr,eq⟩
  · exact ⟨(Before n,n),.inr ⟨n,ge,rfl⟩,rfl⟩

private theorem first_bounds (hr : r ∈ rules) :
    (∃ j, j ∈ r.1) ∧ ∀ j, j ∈ r.1 → j<17 := by
  have inside (ns) (c : LocalCheck.includes (Before 17) ns=true) :
      ∀ j, j ∈ ns → j<17 :=
    fun _ hj => before_iff.mp (LocalCheck.includes_iff.mp c _ hj)
  unfold rules at hr
  repeat' (cases hr <;> first | exact ⟨⟨_,.head _⟩,inside _ rfl⟩ | rename_i hr)

private theorem listed_split (hr : Listed r) :
    r ∈ rules ∨ (17 ≤ r.2 ∧ (∃ j, j ∈ r.1) ∧ ∀ j, j ∈ r.1 → j<r.2) := by
  rcases hr with g|⟨n,ge,rfl⟩
  · have sides {rs : NativeClosureProof.Table} (t : r ∈ rs ++ extra) : r ∈ rs ∨ r ∈ extra := by
      induction rs with
      | nil => exact .inr t
      | cons a as ih =>
        cases t with
        | head => exact .inl (.head _)
        | tail _ k => exact (ih k).elim (fun b => .inl (.tail _ b)) Or.inr
    rcases sides g with h|h
    · exact .inl h
    have inside (n ns) (c : LocalCheck.includes (Before n) ns=true) :
        ∀ j, j ∈ ns → j<n :=
      fun _ hj => before_iff.mp (LocalCheck.includes_iff.mp c _ hj)
    apply Or.inr
    unfold extra at h
    repeat' (cases h <;> first | exact ⟨by decide,⟨_,.head _⟩,inside _ _ rfl⟩ | rename_i h)
  · exact .inr ⟨Nat.le_trans (by decide : 17≤20) ge,
      ⟨16,before_iff.mpr (Nat.lt_of_lt_of_le (by decide : 16<20) ge)⟩,
      fun _ hj => before_iff.mp hj⟩

theorem listed_nonempty (hr : Listed r) : ∃ j, j ∈ r.1 :=
  (listed_split hr).elim (fun g => (first_bounds g).1) (fun g => g.2.1)

theorem InfiniteEquation.first (h : InfiniteEquation V) :
    Equation (fun j => V j ∧ j<17) := by
  intro j
  constructor
  · rintro ⟨hv,lt⟩
    obtain ⟨r,hr,rfl,hp⟩ := (h j).mp hv
    have old := (listed_split hr).resolve_right (fun b => Nat.not_lt_of_ge b.1 lt)
    exact ⟨r,old,rfl,fun n hn => ⟨hp n hn,(first_bounds old).2 n hn⟩⟩
  · rintro ⟨r,hr,rfl,hp⟩
    exact ⟨(h _).mpr ⟨r,.inl (List.mem_append_left _ hr),rfl,fun n hn => (hp n hn).1⟩,
      head_lt r hr⟩

private theorem infinite_equivalent (h : InfiniteEquation V) (n : Nat) : V n ↔ V 16 := by
  suffices ∀ k j, j<k → (V j ↔ V 16) from this _ n (Nat.lt_succ_self _)
  refine Nat.rec (fun j lt => False.elim (Nat.not_lt_zero j lt)) ?_
  intro k ih j hj
  rcases Nat.lt_or_ge j 17 with lt|ge
  · have e := equation_iff.mp h.first j
    exact ⟨fun v => (e.mp ⟨v,lt⟩).1.1,fun v => (e.mpr ⟨⟨v,by decide⟩,lt⟩).1⟩
  · have prior (a : Rule) (ha : Listed a) (eq : a.2=j) (i) (hi : i ∈ a.1) : V i ↔ V 16 := by
      have recent := (listed_split ha).resolve_left
        (fun g => Nat.not_lt_of_ge ge (eq ▸ head_lt a g))
      exact ih i (Nat.lt_of_lt_of_le (eq ▸ recent.2.2 i hi) (Nat.le_of_lt_succ hj))
    constructor
    · intro v
      obtain ⟨a,ha,eq,hp⟩ := (h j).mp v
      obtain ⟨i,hi⟩ := listed_nonempty ha
      exact (prior a ha eq i hi).mp (hp i hi)
    · intro v
      obtain ⟨a,ha,eq⟩ := listed_cover j
      exact (h j).mpr ⟨a,ha,eq,fun i hi => (prior a ha eq i hi).mpr v⟩

theorem infinite_iff : InfiniteEquation V ↔ ∀ j, V j ↔ V 16 := by
  refine ⟨infinite_equivalent,fun g j => ?_⟩
  constructor
  · intro v
    obtain ⟨a,ha,eq⟩ := listed_cover j
    exact ⟨a,ha,eq,fun i _ => (g i).mpr ((g j).mp v)⟩
  · rintro ⟨a,ha,_,hp⟩
    obtain ⟨i,hi⟩ := listed_nonempty ha
    exact (g j).mpr ((g i).mp (hp i hi))

theorem infinite_nonempty_iff : InfiniteEquation V ∧ (∃ n, V n) ↔ ∀ n, V n := by
  constructor
  · rintro ⟨h,n,hn⟩ j
    exact (infinite_iff.mp h j).mpr ((infinite_iff.mp h n).mp hn)
  · intro g
    exact ⟨infinite_iff.mpr (fun j => ⟨fun _ => g 16,fun _ => g j⟩),16,g 16⟩

theorem unique_infinite (hv : InfiniteEquation V) (hx : ∃ n, V n)
    (hw : InfiniteEquation W) (hy : ∃ n, W n) : ∀ n, V n ↔ W n :=
  fun n => ⟨fun _ => infinite_nonempty_iff.mp ⟨hw,hy⟩ n,
    fun _ => infinite_nonempty_iff.mp ⟨hv,hx⟩ n⟩

#print axioms listed_nonempty
#print axioms InfiniteEquation.first
#print axioms infinite_iff
#print axioms infinite_nonempty_iff
#print axioms unique_infinite
#print axioms Listed
#print axioms InfiniteEquation
#print axioms listed_proper
#print axioms listed_cover
end Concise.NativeIncidenceDiagram.LocalBook
