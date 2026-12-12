import NativeClosureSynthesis
import NativeClosureWire
import NativeMarkRules
import NativeRankRules
import NativeReturnRules

/-! The implication table is validated independently of its three input
lists. Forward and backward proof searches start from different facts.
They must produce the same closed set, including the inputs of the other. -/
set_option genInjectivity false
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof
open NativeSelection (Vec Joint)
open NativeRelationSelection (Relation First Stable orthogonal)
variable {m : Nat}

theorem valid (u v : Vec m) (P : Relation m) : Models (holds u v P) theory :=
  join (join (join (mark_valid u v P) (rank_valid u v P)) (return_valid u v P)) (converse_valid u v P)

inductive Start where
  | first
  | stable
  | reverse
deriving DecidableEq

def premises : Start → List Nat
  | .first => [matching,marked]
  | .stable => [matching,marked,repeats]
  | .reverse => [joint,canonical]

def conclusions : Start → List Nat
  | .first => [0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,25,26]
  | _ => List.range 30

def question (s : Start) : Question := (premises s,conclusions s)
def generated (s : Start) : Proof := (saturate theory (premises s)).2

theorem checked (s : Start) : complete theory (question s) (generated s)=true := by
  cases s <;> decide

theorem generated_size : (generated .first).length=17 ∧
    (generated .stable).length=27 ∧ (generated .reverse).length=28 := by decide

theorem no_seeds : (saturate theory []).1.2=[] := by decide

theorem exact_closure (s : Start) (i : Nat) :
    i ∈ conclusions s ↔ ∀ V, Models V theory → Holds V (premises s) → V i :=
  least (checked s) i

theorem identical_closure (i : Nat) :
    (∀ V, Models V theory → Holds V (premises .stable) → V i) ↔
    (∀ V, Models V theory → Holds V (premises .reverse) → V i) :=
  (exact_closure .stable i).symm.trans (exact_closure .reverse i)

/-- The program of the first round reaches dimension two. No proof
from those two premises can also prove the original unit length. -/
theorem limits :
    (∀ p, check theory (premises .first,[unit]) p=false) ∧
    (∀ p, check theory ([matching,repeats],[two]) p=false) ∧
    (∀ p, check theory ([marked,repeats],[two]) p=false) := by
  have fails (xs : List Nat) (i : Nat)
      (h : check theory (xs,[i]) (saturate theory xs).2=false) (p : Proof) :
      check theory (xs,[i]) p=false := by
    cases he : check theory (xs,[i]) p with
    | false => rfl
    | true => exact Bool.noConfusion (h.symm.trans
        ((check_saturated_iff theory (xs,[i])).mpr (sound he)))
  exact ⟨fails _ _ (by decide),fails _ _ (by decide),fails _ _ (by decide)⟩

def Inputs (s : Start) (u v : Vec m) (P : Relation m) : Prop :=
  Holds (holds u v P) (premises s)

theorem first_iff (u v : Vec m) (P : Relation m) :
    Inputs .first u v P ↔ First u v P := by
  constructor
  · exact fun h => ⟨h matching (by decide),h marked (by decide)⟩
  · intro h i hi
    simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact h.1
    · exact h.2

theorem stable_iff (u v : Vec m) (P : Relation m) :
    Inputs .stable u v P ↔ Stable u v P := by
  constructor
  · exact fun h => ⟨⟨h matching (by decide),h marked (by decide)⟩,h repeats (by decide)⟩
  · intro h i hi
    simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2

theorem reverse_iff (u v : Vec m) (P : Relation m) :
    Inputs .reverse u v P ↔ Joint u v ∧ P=orthogonal := by
  constructor
  · exact fun h => ⟨h joint (by decide),h canonical (by decide)⟩
  · intro h i hi
    simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact h.1
    · exact h.2

end Concise.NativeIncidenceClaims
