import NativeReplaySolution

/-! The chart returns the nine tests. All other addresses are
produced by a single forward pass, with the earlier journal (16)
between the recovered point conditions (14) and the chart (15). -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
variable {V W : Interpretation}

def rules : Table := [
  ([15],0),
  ([15],1),
  ([15],2),
  ([15],3),
  ([15],4),
  ([15],5),
  ([15],6),
  ([15],7),
  ([1,2,3,4,5,6,17],8),
  ([1,2,3,4,5,8,17],9),
  ([1,2,3,4,5,8,17],10),
  ([1,2,3,4,5,7,8,9,10,17],11),
  ([1,9,10,11,17],12),
  ([12],13),
  ([0,1,9,10,11,13,17],14),
  ([16],15),
  ([14],16),
  ([15],17)
]

def Equation (V : Interpretation) :=
  ∀ n, V n ↔ ∃ r ∈ rules, r.2=n ∧ Holds V r.1

/-- Move the chart to the bottom. Every premise of every other
rule has lower rank, and each rule has at least one premise. -/
private def rank (i : Nat) := if i=15 then 0 else if i=17 then 1 else i.succ

private def Prior (i x : Nat) := x<18 ∧ x≠i ∧ (i=15 ∨ rank x<rank i)

private inductive Earlier (i : Nat) : List Nat → Prop where
  | nil : Earlier i []
  | cons {x xs} : Prior i x → Earlier i xs → Earlier i (x::xs)

private inductive Chain : Nat → Table → Prop where
  | stop : Chain 18 []
  | step {i x xs rs} : i<18 → Earlier i (x::xs) → Chain i.succ rs →
      Chain i (((x::xs),i)::rs)

private theorem ordered : Chain 0 rules := by
  unfold rules
  repeat' first | apply Chain.step | apply Chain.stop | apply Earlier.cons |
    apply Earlier.nil | unfold Prior rank; decide | decide

private theorem Earlier.get {i x xs} (h : Earlier i xs) (hx : x ∈ xs) : Prior i x := by
  induction h with
  | nil => cases hx
  | cons hp _ ih =>
    cases hx with
    | head => exact hp
    | tail _ hj => exact ih hj

private theorem Chain.lookup {i n rs} (h : Chain i rs) (hi : i≤n) (hn : n<18) :
    ∃ r ∈ rs, r.2=n := by
  induction h with
  | stop => exact False.elim (Nat.not_lt_of_ge hi hn)
  | @step i x xs rs _ _ _ ih =>
    cases Nat.eq_or_lt_of_le hi with
    | inl he => exact ⟨_,.head _,he⟩
    | inr hl =>
      obtain ⟨r,hr,he⟩ := ih hl
      exact ⟨r,.tail _ hr,he⟩

private theorem Chain.valid {i rs r} (h : Chain i rs) (hr : r ∈ rs) :
    r.2<18 ∧ (∃ j, j ∈ r.1) ∧ Earlier r.2 r.1 := by
  induction h with
  | stop => cases hr
  | step hb hp _ ih =>
    cases hr with
    | head => exact ⟨hb,⟨_,.head _⟩,hp⟩
    | tail _ ht => exact ih ht

theorem has_rule {n : Nat} (hn : n<18) : ∃ r ∈ rules, r.2=n :=
  ordered.lookup (Nat.zero_le _) hn

theorem proper {r : Rule} (hr : r ∈ rules) :
    r.2<18 ∧ (∃ j, j ∈ r.1) ∧ ∀ j ∈ r.1, j<18 ∧ j≠r.2 := by
  have h := ordered.valid hr
  exact ⟨h.1,h.2.1,fun _ hj => ⟨(h.2.2.get hj).1,(h.2.2.get hj).2.1⟩⟩

private theorem descend (h : Equation V) (n : Nat) (hv : V n) : V 15 := by
  suffices ∀ k i, rank i<k → V i → V 15 from this _ n (Nat.lt_succ_self _) hv
  intro k
  induction k with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro i hi ht
    obtain ⟨r,hr,rfl,hp⟩ := (h i).mp ht
    obtain ⟨_,⟨j,hj⟩,hpr⟩ := ordered.valid hr
    exact (hpr.get hj).2.2.elim (fun he => he ▸ ht)
      (fun hl => ih j (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hi)) (hp _ hj))

private theorem ascend (h : Equation V) (hc : V 15) (n : Nat) (hn : n<18) : V n := by
  suffices ∀ k i, rank i<k → i<18 → V i from this _ n (Nat.lt_succ_self _) hn
  intro k
  induction k with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro i hi hb
    obtain ⟨r,hr,rfl⟩ := has_rule hb
    cases Nat.decEq r.2 15 with
    | isTrue he => exact he.symm ▸ hc
    | isFalse he =>
      refine (h _).mpr ⟨r,hr,rfl,fun j hj => ?_⟩
      have hp := (ordered.valid hr).2.2.get hj
      exact ih j (Nat.lt_of_lt_of_le (hp.2.2.resolve_left he) (Nat.le_of_lt_succ hi)) hp.1

theorem equation_iff : Equation V ↔ ∀ n, V n ↔ V 15 ∧ n<18 := by
  constructor
  · intro h n
    refine ⟨fun hn => ⟨descend h n hn,?_⟩,fun ha => ascend h ha.1 n ha.2⟩
    obtain ⟨r,hr,rfl,_⟩ := (h n).mp hn
    exact (proper hr).1
  · intro h n
    constructor
    · intro hn
      obtain ⟨hc,hb⟩ := (h n).mp hn
      obtain ⟨r,hr,he⟩ := has_rule hb
      exact ⟨r,hr,he,fun j hj => (h j).mpr ⟨hc,((proper hr).2.2 j hj).1⟩⟩
    · rintro ⟨r,hr,rfl,hp⟩
      obtain ⟨hb,⟨j,hj⟩,_⟩ := proper hr
      exact (h _).mpr ⟨((h j).mp (hp j hj)).1,hb⟩

theorem nonempty_iff : Equation V ∧ (∃ n, V n) ↔ ∀ n, V n ↔ n<18 := by
  constructor
  · rintro ⟨h,n,hn⟩ i
    exact ⟨fun hi => ((equation_iff.mp h i).mp hi).2,ascend h (descend h n hn) i⟩
  · intro hf
    have hc := (hf 15).mpr (by decide)
    exact ⟨equation_iff.mpr (fun i => ⟨fun h => ⟨hc,(hf i).mp h⟩,
      fun h => (hf i).mpr h.2⟩),15,hc⟩

theorem unique_nonempty (hv : Equation V) (hx : ∃ n, V n) (hw : Equation W) (hy : ∃ n, W n) :
    ∀ n, V n ↔ W n :=
  fun n => (nonempty_iff.mp ⟨hv,hx⟩ n).trans (nonempty_iff.mp ⟨hw,hy⟩ n).symm

/-- One forward construction and all eighteen missing-fact tasks. -/
def basis := [0,1,2,3,4,5,6,7,17]
def allFacts := List.range 18
abbrev Task := Option (Fin 18)
def omitOne (a : Fin 18) := allFacts.filter (fun n => decide (n≠a.val))
def start : Task → List Nat
  | none => basis
  | some a => omitOne a
def query (t : Task) : Question := (start t,allFacts)
def answer (t : Task) : Proof := (saturate rules (start t)).2

theorem omit_iff (a : Fin 18) (n : Nat) : n ∈ omitOne a ↔ n<18 ∧ n≠a.val := by
  simp only [omitOne,allFacts,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem build : complete rules (query none) (answer none)=true ∧
    answer none=[8,9,10,11,12,13,14,16,15] := by decide

theorem restores : ∀ a : Fin 18, complete rules (query (some a)) (answer (some a))=true ∧
    answer (some a)=[a.val] := by decide

theorem accepted (t : Task) : complete rules (query t) (answer t)=true := by
  cases t with
  | none => exact build.1
  | some a => exact (restores a).1

theorem consequence (n : Nat) : n<18 ↔ ∀ V, Models V rules → Holds V basis → V n :=
  List.mem_range.symm.trans (least build.1 n)

/-- No forward proof, even with repeated rule uses, can recover the
chart from a proper subset of the nine tested facts. -/
theorem chart_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, check rules (xs,[15]) p=true) ↔ basis ⊆ xs := by
  have trials : basis.all (fun i => decide (15 ∉ (saturate rules (basis.erase i)).1.2))=true := by
    decide
  constructor
  · rintro ⟨p,hp⟩ i hi
    by_cases hx : i ∈ xs
    · exact hx
    apply False.elim
    apply of_decide_eq_true (List.all_eq_true.mp trials i hi)
    apply (saturated_iff _ _ _).mpr
    intro V hv hs
    apply sound hp V hv _ 15 (.head _)
    intro j hj
    have hji : j≠i := fun he => hx (he ▸ hj)
    exact hs _ ((List.mem_erase_of_ne hji).mpr (sub hj))
  · intro h
    refine ⟨(saturate rules xs).2,(check_saturated_iff _ _).mpr ?_⟩
    intro V hv hs n hn
    obtain rfl := List.mem_singleton.mp hn
    exact (consequence 15).mp (by decide) V hv (fun _ hi => hs _ (h hi))

#print axioms ordered
#print axioms has_rule
#print axioms proper
#print axioms equation_iff
#print axioms nonempty_iff
#print axioms unique_nonempty
#print axioms build
#print axioms restores
#print axioms accepted
#print axioms consequence
#print axioms chart_proof_iff
end Concise.NativeIncidenceDiagram.TransferBook
