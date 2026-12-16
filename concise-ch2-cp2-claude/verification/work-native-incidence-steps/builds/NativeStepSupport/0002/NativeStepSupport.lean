import NativeStepLedger

/-! Deletion recovery provides an actual supporting rule without a
classical choice or a decision about truth. For tables without direct
self-premises this characterizes exact support at every address. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
open NativeClaimRecovery (Recoverable)
variable {V : Interpretation} {T : Table} {i : Nat} {xs : List Nat} {p : Proof}

/-- In the auxiliary model the deleted address carries its own evidence
of support. All its other initial facts are already valid there. -/
theorem entails_deletion (hv : Models V T) (hi : i ∉ xs) (hx : Holds V xs)
    (he : Entails T (xs,[i])) : ∃ r ∈ T, r.2=i ∧ Holds V r.1 := by
  let W : Interpretation := fun j => V j ∧ (j=i → ∃ r ∈ T, r.2=i ∧ Holds V r.1)
  have hm : Models W T := by
    intro r hr hw
    have ha : Holds V r.1 := fun j hj => (hw j hj).1
    exact ⟨hv r hr ha,fun eq => ⟨r,hr,eq,ha⟩⟩
  have hw : Holds W xs :=
    fun j hj => ⟨hx j hj,fun eq => False.elim (hi (eq ▸ hj))⟩
  exact (he W hm hw i (.head _)).2 rfl

theorem checked_deletion (hv : Models V T) (hi : i ∉ xs) (hx : Holds V xs)
    (hp : check T (xs,[i]) p=true) : ∃ r ∈ T, r.2=i ∧ Holds V r.1 :=
  entails_deletion hv hi hx (sound hp)

theorem recoverable_support (h : Recoverable T V) :
    ∀ n, V n ↔ ∃ r ∈ T, r.2=n ∧ Holds V r.1 := by
  intro n
  constructor
  · intro hn
    obtain ⟨ys,hi,hy,he⟩ := h.2 n hn
    exact entails_deletion h.1 hi hy he
  · rintro ⟨r,hr,rfl,hp⟩
    exact h.1 r hr hp

theorem support_recoverable (proper : ∀ r ∈ T, r.2 ∉ r.1)
    (h : ∀ n, V n ↔ ∃ r ∈ T, r.2=n ∧ Holds V r.1) : Recoverable T V := by
  refine ⟨fun r hr hp => (h _).mpr ⟨r,hr,rfl,hp⟩,fun i hi => ?_⟩
  obtain ⟨r,hr,rfl,hp⟩ := (h i).mp hi
  refine ⟨r.1,proper r hr,hp,?_⟩
  intro W hw hs j hj
  change j ∈ [r.2] at hj
  cases hj with
  | head => exact hw r hr hs
  | tail _ he => cases he

theorem recovery_iff : Recoverable rules V ↔ Equation V :=
  ⟨recoverable_support,support_recoverable (fun _ hr hj => ((proper hr).2.2 _ hj).2 rfl)⟩

private noncomputable def allRows {α : Type} (f : α → Bool) : List α → Bool :=
  List.rec true (fun a _ b => f a && b)

private theorem select_row {α : Type} {f : α → Bool} {ys : List α} {a : α}
    (h : allRows f ys=true) (ha : a ∈ ys) : f a=true := by
  induction ha with
  | head =>
    change (_ && _)=true at h
    cases he : f a with
    | true => rfl
    | false => rw [he] at h; exact Bool.noConfusion h
  | tail b _ ih =>
    change (f b && _)=true at h
    cases he : f b with
    | true => rw [he] at h; exact ih h
    | false => rw [he] at h; exact Bool.noConfusion h

theorem journal_no_self (r : Rule) (hr : r ∈ Journal.rules) : r.2 ∉ r.1 := by
  have ok : allRows (fun r => allRows (fun j => decide (j≠r.2)) r.1) Journal.rules=true := by
    decide
  have row := select_row ok hr
  intro hj
  have bad := select_row row hj
  exact of_decide_eq_true bad rfl

theorem journal_recovery_iff : Recoverable Journal.rules V ↔ Journal.Equation V :=
  ⟨recoverable_support,support_recoverable journal_no_self⟩

#print axioms entails_deletion
#print axioms checked_deletion
#print axioms recoverable_support
#print axioms support_recoverable
#print axioms recovery_iff
#print axioms journal_no_self
#print axioms journal_recovery_iff
end Concise.NativeIncidenceDiagram.TransferBook
