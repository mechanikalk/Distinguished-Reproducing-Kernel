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
  repeat' first | exact hi | cases hb with
    | head => exact hi
    | tail _ hm => rename_i hb

private theorem tests (xs : List Nat) (h : Holds (reads xs) basis) : basis ⊆ xs := by
  intro i hi
  have hv := h i hi
  unfold basis at hi
  repeat' first | exact hv | cases hi with
    | head => exact hv
    | tail _ hm => rename_i hi

private theorem valid (xs : List Nat) : Models (reads xs) rules := by
  intro r hr hp
  unfold rules at hr
  repeat' cases hr with
    | head =>
      first
      | exact True.intro
      | exact tests xs hp
      | exact hp 14 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      | exact (show basis ⊆ xs from hp 16 (.head _))
          (LocalCheck.present_iff.mp rfl)
    | tail _ ht => rename_i hr

#print axioms inputs
#print axioms tests
#print axioms valid
end Concise.NativeIncidenceDiagram.LocalBook
