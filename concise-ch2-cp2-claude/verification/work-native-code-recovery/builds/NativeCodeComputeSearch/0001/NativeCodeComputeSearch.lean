import NativeCodeSearch

/-! Two searches stop at the same syntactic index whenever their tests
agree pointwise. Accessibility is used only for termination. No equality
of predicates, decision procedures or proofs of existence is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

private def MissStep (P : Nat → Prop) (m n : Nat) := m=n.succ ∧ ¬ P n

private def walkCode (P : Nat → Prop) (d : ∀ n, Decidable (P n))
    (n : Nat) (a : Acc (MissStep P) n) : {m : Nat // P m} :=
  WellFounded.fixF (r := MissStep P) (C := fun _ => {m : Nat // P m})
    (fun n rest => match d n with
      | .isTrue yes => ⟨n,yes⟩
      | .isFalse no => rest n.succ ⟨rfl,no⟩) n a

private theorem walk_true (P : Nat → Prop) (d : ∀ n, Decidable (P n))
    (n : Nat) (a : Acc (MissStep P) n) (hit : P n) : (walkCode P d n a).val=n := by
  cases a
  unfold walkCode
  rw [WellFounded.fixF]
  cases eq : d n with
  | isTrue yes => rfl
  | isFalse no => exact False.elim (no hit)

private theorem walk_false (P : Nat → Prop) (d : ∀ n, Decidable (P n))
    (n : Nat) (a : Acc (MissStep P) n) (miss : ¬ P n) :
    (walkCode P d n a).val=(walkCode P d n.succ (a.inv ⟨rfl,miss⟩)).val := by
  cases a
  unfold walkCode
  rw [WellFounded.fixF]
  cases eq : d n with
  | isTrue yes => exact False.elim (miss yes)
  | isFalse no => rfl

private theorem walk_agree {P T : Nat → Prop} (d : ∀ n, Decidable (P n))
    (e : ∀ n, Decidable (T n)) (same : ∀ n, P n ↔ T n) (n : Nat)
    (a : Acc (MissStep P) n) (b : Acc (MissStep T) n) :
    (walkCode P d n a).val=(walkCode T e n b).val := by
  induction a with
  | intro n f ih =>
    cases d n with
    | isTrue hit =>
      exact (walk_true P d n _ hit).trans (walk_true T e n b ((same n).mp hit)).symm
    | isFalse miss =>
      have bad : ¬ T n := fun h => miss ((same n).mpr h)
      exact (walk_false P d n _ miss).trans ((ih n.succ ⟨rfl,miss⟩
        (b.inv ⟨rfl,bad⟩)).trans (walk_false T e n b bad).symm)

theorem search_index_agree {P T : Nat → Prop} (d : ∀ n, Decidable (P n))
    (e : ∀ n, Decidable (T n)) (same : ∀ n, P n ↔ T n)
    (a : ∃ n, P n) (b : ∃ n, T n) :
    (search_index P d a).val=(search_index T e b).val := by
  unfold search_index
  apply walk_agree d e same 0

theorem search_code_agree {P T : GaussianCode → Prop} (d : ∀ z, Decidable (P z))
    (e : ∀ z, Decidable (T z)) (same : ∀ z, P z ↔ T z)
    (a : ∃ z, P z) (b : ∃ z, T z) :
    (search_code P d a).val=(search_code T e b).val := by
  unfold search_code
  apply congrArg readCode
  apply search_index_agree _ _ (fun n => same (readCode n))

#print axioms search_index_agree
#print axioms search_code_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile
