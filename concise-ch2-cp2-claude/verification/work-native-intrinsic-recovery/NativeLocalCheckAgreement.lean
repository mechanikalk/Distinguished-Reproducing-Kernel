import NativeLocalCheck

/-! The constructor-based checker accepts exactly the earlier proof
traces, including the same behavior on malformed or disabled steps.
This comparison is separate from the proof of soundness. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalCheck
open NativeClosureProof (Table Question Proof Interpretation)

theorem fetch_eq (T : Table) (k : Nat) : fetch T k=T[k]? := by
  induction T generalizing k with
  | nil => rfl
  | cons r t ih =>
    cases k with
    | zero => rfl
    | succ j => exact ih j

theorem includes_eq (xs ys : List Nat) : includes xs ys=NativeClosureProof.includes xs ys := by
  exact Bool.eq_iff_iff.mpr (includes_iff.trans (NativeClosureProof.includes_iff _ _).symm)

theorem run_eq (T : Table) (xs : List Nat) (p : Proof) :
    run T xs p=NativeClosureProof.run T xs p := by
  induction p generalizing xs with
  | nil => rfl
  | cons k p ih =>
    rw [run,NativeClosureProof.run,fetch_eq]
    cases T[k]? with
    | none => rfl
    | some r =>
      change (if includes xs r.1 then run T (r.2 :: xs) p else none)=
        (if NativeClosureProof.includes xs r.1 then NativeClosureProof.run T (r.2 :: xs) p else none)
      rw [includes_eq,ih]

theorem check_eq (T : Table) (q : Question) (p : Proof) :
    check T q p=NativeClosureProof.check T q p := by
  unfold check NativeClosureProof.check
  rw [run_eq]
  cases NativeClosureProof.run T q.1 p with
  | none => rfl
  | some ys => exact includes_eq ys _

theorem delete_agreement (T : Table) (V : Interpretation) :
    Delete T V ↔ TransferBook.Delete T V := by
  unfold Delete TransferBook.Delete
  simp only [check_eq]

/-- Inspect concrete traces without using the earlier checker. The
second trace starts on a disabled rule. The third exceeds the table.
The fourth leaves a goal unmet. -/
theorem controls :
    let T : Table := [([3],4),([3,4],5)]
    let q : Question := ([3],[5])
    check T q [0,1]=true ∧ check T q [1,0]=false ∧
      check T q [0,2]=false ∧ check T q [0]=false := by
  decide

#print axioms fetch_eq
#print axioms includes_eq
#print axioms run_eq
#print axioms check_eq
#print axioms delete_agreement
#print axioms controls
end Concise.NativeIncidenceDiagram.LocalCheck
