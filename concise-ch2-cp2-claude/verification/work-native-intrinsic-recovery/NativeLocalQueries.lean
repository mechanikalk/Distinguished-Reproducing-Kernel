import NativeLocalTable
import NativeLocalCheckAgreement

/-! Synthesize a forward proof from the eight test addresses and
a separate repair proof for each missing address. Minimality refers
to derivability by this finite table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof

def basis := [0,1,2,3,4,5,6,7]
def allFacts := List.range 17
abbrev Task := Option (Fin 17)
def omitOne (a : Fin 17) := allFacts.filter (fun n => decide (n≠a.val))
def start : Task → List Nat
  | none => basis
  | some a => omitOne a
def query (t : Task) : Question := (start t,allFacts)
def answer (t : Task) : Proof := (saturate rules (start t)).2

theorem omit_iff (a : Fin 17) (n : Nat) : n ∈ omitOne a ↔ n<17 ∧ n≠a.val := by
  simp only [omitOne,allFacts,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem build : complete rules (query none) (answer none)=true ∧
    answer none=[8,9,10,11,12,13,14,15,16] := by decide

theorem restores : ∀ a : Fin 17, complete rules (query (some a)) (answer (some a))=true ∧
    answer (some a)=[a.val] := by decide

theorem accepted (t : Task) : complete rules (query t) (answer t)=true := by
  cases t with
  | none => exact build.1
  | some a => exact (restores a).1

theorem consequence (n : Nat) : n<17 ↔ ∀ V, Models V rules → Holds V basis → V n :=
  List.mem_range.symm.trans (least build.1 n)

/-- An interpretation assigning each input its actual membership.
Both rectangle exclusion and the ground require all eight inputs.
All other derived facts may be true freely. -/
private def reads (xs : List Nat) : Interpretation := fun i =>
  if i<8 then i ∈ xs else if i=14 ∨ i=16 then basis ⊆ xs else True

private theorem inputs {xs : List Nat} (sub : xs ⊆ basis) : Holds (reads xs) xs := by
  intro i hi
  have hb := sub hi
  unfold basis at hb
  repeat' first | exact hi | (cases hb <;> first | exact hi | rename_i hb)

private theorem tests (xs : List Nat) (h : Holds (reads xs) basis) : basis ⊆ xs := by
  intro i hi
  have hv := h i hi
  unfold basis at hi
  repeat' first | exact hv | (cases hi <;> first | exact hv | rename_i hi)

private theorem valid (xs : List Nat) : Models (reads xs) rules := by
  intro r hr hp
  unfold rules at hr
  repeat' (cases hr <;> first
      | exact True.intro
      | exact tests xs hp
      | exact hp 14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      | exact (show basis ⊆ xs from hp 16 (.head _))
          (LocalCheck.present_iff.mp rfl)
      | rename_i hr)

/-- Replay the same proof with more initial facts. -/
theorem replay_mono {T : Table} {xs ys zs : List Nat} {p : Proof} (sub : xs ⊆ zs)
    (h : LocalCheck.check T (xs,ys) p=true) : LocalCheck.check T (zs,ys) p=true := by
  induction p generalizing xs zs with
  | nil =>
    change LocalCheck.includes xs ys=true at h
    exact LocalCheck.includes_iff.mpr (fun i hi => sub (LocalCheck.includes_iff.mp h i hi))
  | cons i is ih =>
    unfold LocalCheck.check at h ⊢
    rw [LocalCheck.run] at h ⊢
    cases he : LocalCheck.fetch T i with
    | none => rw [he] at h; exact Bool.noConfusion h
    | some r =>
      rw [he] at h
      dsimp only at h ⊢
      cases ha : LocalCheck.includes xs r.1 with
      | false => rw [ha] at h; exact Bool.noConfusion h
      | true =>
        have hb : LocalCheck.includes zs r.1=true :=
          LocalCheck.includes_iff.mpr (fun j hj => sub (LocalCheck.includes_iff.mp ha j hj))
        rw [ha] at h
        rw [hb]
        refine ih (xs:=r.2::xs) (zs:=r.2::zs) ?_ h
        intro j hj
        cases hj with
        | head => exact .head _
        | tail _ ht => exact .tail _ (sub ht)

/-- A proof of the ground address from a subset of the eight tests
must have started with all eight. -/
theorem local_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, LocalCheck.check rules (xs,[16]) p=true) ↔ basis ⊆ xs := by
  constructor
  · rintro ⟨p,hp⟩
    exact LocalCheck.sound hp _ (valid xs) (inputs sub) 16 (.head _)
  · exact fun h => ⟨[8,9,10,11,12,13,14,16],replay_mono h (by decide)⟩

theorem ground_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, check rules (xs,[16]) p=true) ↔ basis ⊆ xs := by
  have h := local_proof_iff xs sub
  simp only [LocalCheck.check_eq] at h
  exact h

theorem chart_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, check rules (xs,[16]) p=true) ↔ basis ⊆ xs :=
  ground_proof_iff xs sub

#print axioms omit_iff
#print axioms build
#print axioms restores
#print axioms accepted
#print axioms consequence
#print axioms replay_mono
#print axioms local_proof_iff
#print axioms ground_proof_iff
#print axioms chart_proof_iff
end Concise.NativeIncidenceDiagram.LocalBook
