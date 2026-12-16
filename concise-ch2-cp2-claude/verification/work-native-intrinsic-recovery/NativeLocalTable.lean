import NativeLocalCheck

/-! The eight incidence tests are returned by address 16. All other
premises are strictly earlier than their conclusions. Hence the same
induction proves both directions of the support equation. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Table Interpretation Holds)
variable {V W : Interpretation}

def rules : Table := [
  ([16],0), ([16],1), ([16],2), ([16],3),
  ([16],4), ([16],5), ([16],6), ([16],7),
  ([1,2,3,4,5,6],8),
  ([1,2,3,4,5,8],9),
  ([1,2,3,4,5,8],10),
  ([1,2,3,4,5,7,9,10],11),
  ([1,9,10,11],12),
  ([1,9,11,12],13),
  ([0,1,2,3,4,5,6,7],14),
  ([1,2,3,4,5],15),
  ([1,9,10,13,14],16)
]

def Equation (V : Interpretation) :=
  ∀ n, V n ↔ ∃ r ∈ rules, r.2=n ∧ Holds V r.1

private def Prior (i x : Nat) := x≠i ∧ (x=16 ∨ x<i)

private inductive Earlier (i : Nat) : List Nat → Prop where
  | nil : Earlier i []
  | cons {x xs} : Prior i x → Earlier i xs → Earlier i (x::xs)

private inductive Chain : Nat → Table → Prop where
  | stop : Chain 17 []
  | step {i x xs rs} : i<17 → Earlier i (x::xs) → Chain i.succ rs →
      Chain i (((x::xs),i)::rs)

private theorem ordered : Chain 0 rules := by
  unfold rules
  repeat' first | apply Chain.step | apply Chain.stop | apply Earlier.cons |
    apply Earlier.nil | unfold Prior; decide | decide

private theorem Earlier.get {i x xs} (h : Earlier i xs) (hx : x ∈ xs) : Prior i x := by
  induction h with
  | nil => cases hx
  | cons hp _ ih =>
    cases hx with
    | head => exact hp
    | tail _ hj => exact ih hj

private theorem Chain.lookup {i n rs} (h : Chain i rs) (hi : i≤n) (hn : n<17) :
    ∃ r ∈ rs, r.2=n := by
  induction h with
  | stop => exact False.elim (Nat.not_lt_of_ge hi hn)
  | step _ _ _ ih =>
    cases Nat.eq_or_lt_of_le hi with
    | inl he => exact ⟨_,.head _,he⟩
    | inr hl =>
      obtain ⟨r,hr,he⟩ := ih hl
      exact ⟨r,.tail _ hr,he⟩

private theorem Chain.valid {i rs r} (h : Chain i rs) (hr : r ∈ rs) :
    r.2<17 ∧ (∃ j, j ∈ r.1) ∧ Earlier r.2 r.1 := by
  induction h with
  | stop => cases hr
  | step hb hp _ ih =>
    cases hr with
    | head => exact ⟨hb,⟨_,.head _⟩,hp⟩
    | tail _ ht => exact ih ht

theorem has_rule {n : Nat} (hn : n<17) : ∃ r ∈ rules, r.2=n :=
  ordered.lookup (Nat.zero_le _) hn

theorem head_lt (r : Rule) (hr : r ∈ rules) : r.2<17 := (ordered.valid hr).1

theorem proper (r : Rule) (hr : r ∈ rules) : r.2 ∉ r.1 :=
  fun hj => ((ordered.valid hr).2.2.get hj).1 rfl

private theorem equivalent (h : Equation V) (n : Nat) (hn : n<17) : V n ↔ V 16 := by
  suffices ∀ k i, i<k → i<17 → (V i ↔ V 16) from this _ n (Nat.lt_succ_self _) hn
  intro k
  induction k with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro i hi hb
    have prior (j : Nat) (hj : Prior i j) : V j ↔ V 16 :=
      hj.2.elim (fun he => he.symm ▸ Iff.rfl)
        (fun hl => ih j (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hi)) (Nat.lt_trans hl hb))
    constructor
    · intro hv
      obtain ⟨r,hr,rfl,hp⟩ := (h i).mp hv
      obtain ⟨_,⟨j,hj⟩,hs⟩ := ordered.valid hr
      exact (prior j (hs.get hj)).mp (hp j hj)
    · intro hv
      obtain ⟨r,hr,rfl⟩ := has_rule hb
      exact (h _).mpr ⟨r,hr,rfl,fun j hj => (prior j ((ordered.valid hr).2.2.get hj)).mpr hv⟩

theorem equation_iff : Equation V ↔ ∀ n, V n ↔ V 16 ∧ n<17 := by
  constructor
  · intro h n
    refine ⟨fun hn => ?_,fun ha => (equivalent h n ha.2).mpr ha.1⟩
    obtain ⟨r,hr,rfl,_⟩ := (h n).mp hn
    have hb := (ordered.valid hr).1
    exact ⟨(equivalent h _ hb).mp hn,hb⟩
  · intro h n
    constructor
    · intro hn
      obtain ⟨hc,hb⟩ := (h n).mp hn
      obtain ⟨r,hr,rfl⟩ := has_rule hb
      refine ⟨r,hr,rfl,fun j hj => (h j).mpr ⟨hc,?_⟩⟩
      exact ((ordered.valid hr).2.2.get hj).2.elim
        (fun he => he.symm ▸ (show 16<17 by decide)) (fun hl => Nat.lt_trans hl hb)
    · rintro ⟨r,hr,rfl,hp⟩
      obtain ⟨hb,⟨j,hj⟩,_⟩ := ordered.valid hr
      exact (h _).mpr ⟨((h j).mp (hp j hj)).1,hb⟩

theorem nonempty_iff : Equation V ∧ (∃ n, V n) ↔ ∀ n, V n ↔ n<17 := by
  constructor
  · rintro ⟨h,n,hn⟩ i
    have g := equation_iff.mp h
    exact ⟨fun hi => ((g i).mp hi).2,fun hi => (g i).mpr ⟨((g n).mp hn).1,hi⟩⟩
  · intro hf
    have hc := (hf 16).mpr (by decide)
    exact ⟨equation_iff.mpr (fun i => ⟨fun h => ⟨hc,(hf i).mp h⟩,
      fun h => (hf i).mpr h.2⟩),16,hc⟩

theorem unique_nonempty (hv : Equation V) (hx : ∃ n, V n) (hw : Equation W) (hy : ∃ n, W n) :
    ∀ n, V n ↔ W n :=
  fun n => (nonempty_iff.mp ⟨hv,hx⟩ n).trans (nonempty_iff.mp ⟨hw,hy⟩ n).symm

#print axioms rules
#print axioms Equation
#print axioms ordered
#print axioms has_rule
#print axioms head_lt
#print axioms proper
#print axioms equation_iff
#print axioms nonempty_iff
#print axioms unique_nonempty
end Concise.NativeIncidenceDiagram.LocalBook
