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

/-- A proof of the ground address from a subset of the eight tests
must have started with all eight. -/
theorem ground_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, check rules (xs,[16]) p=true) ↔ basis ⊆ xs := by
  have trials : basis.all (fun i => decide (16 ∉ (saturate rules (basis.erase i)).1.2))=true := by
    decide
  constructor
  · rintro ⟨p,hp⟩ i hi
    by_cases hx : i ∈ xs
    · exact hx
    apply False.elim
    apply of_decide_eq_true (List.all_eq_true.mp trials i hi)
    apply (saturated_iff _ _ _).mpr
    intro V hv hs
    apply sound hp V hv _ 16 (.head _)
    intro j hj
    have hji : j≠i := fun he => hx (he ▸ hj)
    exact hs _ ((List.mem_erase_of_ne hji).mpr (sub hj))
  · intro h
    refine ⟨(saturate rules xs).2,(check_saturated_iff _ _).mpr ?_⟩
    intro V hv hs n hn
    obtain rfl := List.mem_singleton.mp hn
    exact (consequence 16).mp (by decide) V hv (fun _ hi => hs _ (h hi))

theorem chart_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, check rules (xs,[16]) p=true) ↔ basis ⊆ xs :=
  ground_proof_iff xs sub

theorem local_proof_iff (xs : List Nat) (sub : xs ⊆ basis) :
    (∃ p, LocalCheck.check rules (xs,[16]) p=true) ↔ basis ⊆ xs := by
  simp only [LocalCheck.check_eq]
  exact ground_proof_iff xs sub

#print axioms omit_iff
#print axioms build
#print axioms restores
#print axioms accepted
#print axioms consequence
#print axioms ground_proof_iff
#print axioms chart_proof_iff
#print axioms local_proof_iff
end Concise.NativeIncidenceDiagram.LocalBook
