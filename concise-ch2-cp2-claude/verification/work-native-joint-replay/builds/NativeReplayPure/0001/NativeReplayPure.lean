import NativeReplayFixed

/-! Two constructive inductions on one finite ranking. Each supported
fact leads down to the chart. Conversely each other address has at
least one production whose premises all have lower ranks. The checks
inspect the original table and require no decision procedure for V. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.Journal.Pure
open NativeClosureProof
variable {α : Type} {V W : Interpretation}

private def every (p : α → Bool) : List α → Bool :=
  List.rec true (fun x _ y => p x && y)

private def someOf (p : α → Bool) : List α → Bool :=
  List.rec false (fun x _ y => p x || y)

private def below (p : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun n h => p n && h)

private theorem both {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl,h⟩

private theorem either {a b : Bool} (h : (a || b)=true) : a=true ∨ b=true := by
  cases a with
  | false => exact .inr h
  | true => exact .inl rfl

private theorem every_get {p : α → Bool} {xs : List α} (h : every p xs=true)
    {x : α} (hx : x ∈ xs) : p x=true := by
  induction hx with
  | head => exact (both h).1
  | tail y _ ih => exact ih (both h).2

private theorem some_get {p : α → Bool} {xs : List α} (h : someOf p xs=true) :
    ∃ x ∈ xs, p x=true := by
  induction xs with
  | nil => exact Bool.noConfusion h
  | cons y ys ih =>
    cases either h with
    | inl hy => exact ⟨y,.head _,hy⟩
    | inr ht =>
      obtain ⟨x,hx,hp⟩ := ih ht
      exact ⟨x,.tail _ hx,hp⟩

private theorem below_get {p : Nat → Bool} {m n : Nat} (h : below p m=true)
    (hn : n<m) : p n=true := by
  change Nat.succ n ≤ m at hn
  induction hn with
  | refl => exact (both h).1
  | step _ ih => exact ih (both h).2

private def rank : Nat → Nat :=
  List.rec (motive := fun _ : List Nat => Nat → Nat) (fun _ => 0)
    (fun k _ g => Nat.rec k (fun i _ => g i))
    [2,2,2,3,3,4,5,6,7,7,8,9,10,10,0,1,1,11,12,1,2,13,13,13,13,14,14,14,14,2,2,1,2,4,13]

private def source (r : Rule) : Bool :=
  decide (r.2<35) && someOf (fun j => decide (r.2=14) || decide (rank j<rank r.2)) r.1

private def target (n : Nat) : Bool :=
  someOf (fun r => decide (r.2=n) && (every (fun j => decide (j<35)) r.1 &&
    (decide (n=14) || every (fun j => decide (rank j<rank n)) r.1))) rules

private theorem sources : every source rules=true := by decide
private theorem targets : below target 35=true := by decide

theorem down {r : Rule} (h : r ∈ rules) :
    r.2<35 ∧ ∃ j ∈ r.1, r.2=14 ∨ rank j<rank r.2 := by
  obtain ⟨hb,hw⟩ := both (every_get sources h)
  obtain ⟨j,hj,he⟩ := some_get hw
  exact ⟨of_decide_eq_true hb,j,hj,(either he).imp of_decide_eq_true of_decide_eq_true⟩

theorem up {n : Nat} (hn : n<35) :
    ∃ r ∈ rules, r.2=n ∧ (∀ j ∈ r.1, j<35) ∧ (n=14 ∨ ∀ j ∈ r.1, rank j<rank n) := by
  obtain ⟨r,hr,hs⟩ := some_get (below_get targets hn)
  obtain ⟨he,h⟩ := both hs
  obtain ⟨hb,hd⟩ := both h
  refine ⟨r,hr,of_decide_eq_true he,fun _ hj => of_decide_eq_true (every_get hb hj),?_⟩
  exact (either hd).imp of_decide_eq_true (fun h _ hj => of_decide_eq_true (every_get h hj))

theorem chart (h : Equation V) (hx : ∃ i, V i) : V 14 := by
  obtain ⟨i,hi⟩ := hx
  suffices ∀ k n, rank n<k → V n → V 14 from this _ i (Nat.lt_succ_self _) hi
  intro k
  induction k with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro n hn hv
    obtain ⟨r,hr,rfl,hp⟩ := (h n).mp hv
    obtain ⟨j,hj,he⟩ := (down hr).2
    exact he.elim (fun e => e ▸ hv)
      (fun ht => ih j (Nat.lt_of_lt_of_le ht (Nat.le_of_lt_succ hn)) (hp j hj))

theorem from_chart (h : Equation V) (hc : V 14) (i : Nat) (hi : i<35) : V i := by
  suffices ∀ k n, rank n<k → n<35 → V n from this _ i (Nat.lt_succ_self _) hi
  intro k
  induction k with
  | zero => exact fun _ h _ => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro n hn hu
    obtain ⟨r,hr,he,hb,hd⟩ := up hu
    cases hd with
    | inl e => exact e.symm ▸ hc
    | inr hl =>
      exact (h n).mpr ⟨r,hr,he,fun j hj =>
        ih j (Nat.lt_of_lt_of_le (hl j hj) (Nat.le_of_lt_succ hn)) (hb j hj)⟩

theorem full_equation (hf : ∀ n, V n ↔ n<35) : Equation V := by
  intro n
  constructor
  · intro hn
    obtain ⟨r,hr,he,hb,_⟩ := up ((hf n).mp hn)
    exact ⟨r,hr,he,fun j hj => (hf j).mpr (hb j hj)⟩
  · rintro ⟨r,hr,rfl,_⟩
    exact (hf _).mpr (down hr).1

theorem empty_equation (hz : ∀ n, ¬ V n) : Equation V := by
  intro n
  refine ⟨fun hn => False.elim (hz n hn),?_⟩
  rintro ⟨r,hr,_,hp⟩
  obtain ⟨j,hj,_⟩ := (down hr).2
  exact False.elim (hz j (hp j hj))

theorem nonempty_iff :
    Equation V ∧ (∃ n, V n) ↔ ∀ n, V n ↔ n<35 := by
  constructor
  · rintro ⟨h,hx⟩ n
    refine ⟨?_,from_chart h (chart h hx) n⟩
    intro hn
    obtain ⟨r,hr,rfl,_⟩ := (h n).mp hn
    exact (down hr).1
  · exact fun h => ⟨full_equation h,0,(h 0).mpr (by decide)⟩

theorem unique_nonempty (hv : Equation V) (hx : ∃ n, V n)
    (hw : Equation W) (hy : ∃ n, W n) : ∀ n, V n ↔ W n :=
  fun n => (nonempty_iff.mp ⟨hv,hx⟩ n).trans (nonempty_iff.mp ⟨hw,hy⟩ n).symm

#print axioms sources
#print axioms targets
#print axioms down
#print axioms up
#print axioms chart
#print axioms from_chart
#print axioms empty_equation
#print axioms full_equation
#print axioms nonempty_iff
#print axioms unique_nonempty
end Concise.NativeIncidenceDiagram.Journal.Pure
