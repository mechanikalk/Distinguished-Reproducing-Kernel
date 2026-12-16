import NativeStepSolution

/-! A proof consists of rule indices, in order. Fetch and membership
inspect list constructors. The soundness argument is independent of
the proposition being queried, including when it is undecidable. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.LocalCheck
open NativeClosureProof (Rule Table Question Proof Interpretation Models Holds Entails)
open NativeClaimRecovery (Recoverable)
variable {T : Table} {r : Rule} {V : Interpretation} {i : Nat} {xs ys : List Nat}
  {q : Question} {p : Proof}

def fetch : Table → Nat → Option Rule
  | [], _ => none
  | r :: _, .zero => some r
  | _ :: t, .succ k => fetch t k

def present (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => decide (i=j) || present i js

def includes (xs : List Nat) : List Nat → Bool
  | [] => true
  | j :: js => present j xs && includes xs js

def run (T : Table) : List Nat → Proof → Option (List Nat)
  | xs, [] => some xs
  | xs, i :: is =>
    match fetch T i with
    | none => none
    | some r => if includes xs r.1 then run T (r.2 :: xs) is else none

def check (T : Table) (q : Question) (p : Proof) : Bool :=
  match run T q.1 p with
  | none => false
  | some ys => includes ys q.2

def Delete (T : Table) (V : Interpretation) :=
  ∀ n, V n → ∃ xs p, n ∉ xs ∧ Holds V xs ∧ check T (xs,[n]) p=true

theorem fetch_mem (h : fetch T i=some r) : r ∈ T := by
  induction T generalizing i with
  | nil => change none=some r at h; cases h
  | cons x t ih =>
    revert h
    refine Nat.rec (motive := fun k => fetch (x :: t) k = some r → r ∈ (x :: t)) ?_ ?_ i
    · intro h
      have e : x=r := Option.some.inj h
      exact e ▸ (List.Mem.head t (a:=x))
    · exact fun k _ h => .tail _ (ih (i:=k) h)

theorem mem_fetch (h : r ∈ T) : ∃ k, fetch T k=some r := by
  induction h with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k.succ,hk⟩

theorem present_iff : present i xs=true ↔ i ∈ xs := by
  induction xs with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h,fun h => nomatch h⟩
  | cons j js ih =>
    cases he : Nat.decEq i j with
    | isTrue eq =>
      subst j
      exact ⟨fun _ => .head _,fun _ => by
        change (decide (i=i) || present i js)=true
        rw [decide_eq_true rfl]
        rfl⟩
    | isFalse ne =>
      change (decide (i=j) || present i js)=true ↔ _
      rw [decide_eq_false ne]
      constructor
      · exact fun h => .tail _ (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (ne rfl)
        | tail _ hm => exact ih.mpr hm

theorem includes_iff : includes xs ys=true ↔ ∀ i, i ∈ ys → i ∈ xs := by
  induction ys with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩
  | cons j js ih =>
    change (present j xs && includes xs js)=true ↔ _
    constructor
    · intro h i hi
      cases he : present j xs with
      | false => rw [he] at h; exact Bool.noConfusion h
      | true =>
        rw [he] at h
        cases hi with
        | head => exact present_iff.mp he
        | tail _ hm => exact ih.mp h _ hm
    · intro h
      have first := present_iff.mpr (h j (.head _))
      rw [first]
      exact ih.mpr (fun i hi => h i (.tail _ hi))

theorem run_sound (hv : Models V T) (hx : Holds V xs) (h : run T xs p=some ys) :
    Holds V ys := by
  induction p generalizing xs with
  | nil =>
    have he : xs=ys := Option.some.inj h
    exact he ▸ hx
  | cons i is ih =>
    rw [run] at h
    cases he : fetch T i with
    | none => rw [he] at h; change none=some ys at h; cases h
    | some r =>
      rw [he] at h
      change (if includes xs r.1 then run T (r.2 :: xs) is else none)=some ys at h
      cases ha : includes xs r.1 with
      | false => rw [ha] at h; change none=some ys at h; cases h
      | true =>
        rw [ha] at h
        have hr := hv r (fetch_mem he) (fun j hj => hx _ (includes_iff.mp ha j hj))
        refine ih (xs:=r.2 :: xs) ?_ h
        intro j hj
        cases hj with
        | head => exact hr
        | tail _ ht => exact hx j ht

theorem sound (h : check T q p=true) : Entails T q := by
  intro V hv hx
  unfold check at h
  cases he : run T q.1 p with
  | none => rw [he] at h; exact Bool.noConfusion h
  | some ys =>
    rw [he] at h
    exact fun i hi => run_sound hv hx he i (includes_iff.mp h i hi)

/-- A rule is a one-step proof of its head from precisely its premises. -/
theorem single (h : r ∈ T) : ∃ k, check T (r.1,[r.2]) [k]=true := by
  obtain ⟨k,hk⟩ := mem_fetch h
  have ready : includes r.1 r.1=true := includes_iff.mpr (fun _ h => h)
  refine ⟨k,?_⟩
  have hr : run T r.1 [k]=some (r.2 :: r.1) := by
    rw [run,hk]
    change (if includes r.1 r.1 then _ else _)=_
    rw [ready]
    rfl
  change (match run T r.1 [k] with | none => false | some ys => includes ys [r.2])=true
  rw [hr]
  apply includes_iff.mpr
  intro j hj
  cases hj with
  | head => exact .head _
  | tail _ ht => cases ht

theorem delete_iff (h : Models V T) (noSelf : ∀ r ∈ T, r.2 ∉ r.1) :
    Delete T V ↔ Recoverable T V := by
  constructor
  · intro d
    refine ⟨h,fun n hn => ?_⟩
    obtain ⟨given,p,miss,truths,ok⟩ := d n hn
    exact ⟨given,miss,truths,sound ok⟩
  · intro g n hn
    obtain ⟨r,hr,rfl,hx⟩ := (TransferBook.recoverable_support g n).mp hn
    obtain ⟨k,hk⟩ := single hr
    exact ⟨r.1,[k],noSelf r hr,hx,hk⟩

#print axioms fetch
#print axioms present
#print axioms includes
#print axioms run
#print axioms check
#print axioms Delete
#print axioms fetch_mem
#print axioms mem_fetch
#print axioms present_iff
#print axioms includes_iff
#print axioms run_sound
#print axioms sound
#print axioms single
#print axioms delete_iff
end Concise.NativeIncidenceDiagram.LocalCheck
