import NativeReplayFixed

/-! Every foundational address is omitted once and reconstructed
from other facts. The three additional tasks start with much less.
All proofs are synthesized by the same finite algorithm. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open Replay (Slots record Checked)
variable {X I : Type} {Q : X → X → Prop}

abbrev Task := Route ⊕ Fin 35

def omitOne (a : Fin 35) := allFacts.filter (fun i => decide (i≠a.val))
def start : Task → List Nat
  | .inl s => basis s
  | .inr a => omitOne a

def query (t : Task) : Question := (start t,allFacts)
def answer (t : Task) : Proof := (saturate rules (start t)).2

theorem omit_iff (a : Fin 35) (n : Nat) : n ∈ omitOne a ↔ n<35 ∧ n≠a.val := by
  simp only [omitOne,allFacts,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem restores (a : Fin 35) : complete rules (query (.inr a)) (answer (.inr a))=true := by
  have he : Entails rules (query (.inr a)) := by
    intro V hv hx n hn
    by_cases h : n=a.val
    · obtain ⟨r,hr,hrn⟩ := has_rule n (List.mem_range.mp hn)
      have hp : Holds V r.1 := by
        intro j hj
        refine hx j ((omit_iff _ _).mpr ⟨(proper _ hr).2.2.2 j hj,?_⟩)
        intro eq
        have heq : j=r.2 := eq.trans (hrn.trans h).symm
        exact (proper _ hr).1 (heq ▸ hj)
      rw [← hrn]
      exact hv r hr hp
    · exact hx _ ((omit_iff _ _).mpr ⟨List.mem_range.mp hn,h⟩)
  have hs := (check_saturated_iff _ _).mpr he
  have hsub : includes allFacts (omitOne a)=true :=
    (includes_iff _ _).mpr fun n hn => List.mem_range.mpr ((omit_iff _ _).mp hn).1
  have hc : closed rules allFacts=true := by decide
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hs,hsub⟩,hc⟩

theorem accepted (t : Task) : complete rules (query t) (answer t)=true := by
  cases t with
  | inl s => exact routes s
  | inr a => exact restores a

def codes := record rules query answer
abbrev Bank (I : Type) := I ⊕ Slots Task
def Filed (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  Checked rules query Q u

variable {u : PointState X (Bank I)} {V : Interpretation}

theorem Filed.replay (h : Filed Q u) (t : Task) (hv : Models V rules)
    (h0 : Holds V (start t)) (n : Nat) (hn : n<35) : V n :=
  (Replay.Checked.replay h t n).mp (List.mem_range.mpr hn) V hv h0

theorem Filed.recover (h : Filed Q u) (a : Fin 35) (hv : Models V rules)
    (hx : ∀ j, j<35 → j≠a.val → V j) : a.val ∉ omitOne a ∧ V a.val :=
  ⟨fun he => ((omit_iff a _).mp he).2 rfl,
    h.replay (.inr a) hv (fun j hj => hx j ((omit_iff a _).mp hj).1
      ((omit_iff a _).mp hj).2) a.val a.isLt⟩

#print axioms restores
#print axioms accepted
#print axioms Filed.replay
#print axioms Filed.recover
end Concise.NativeIncidenceDiagram.Journal
