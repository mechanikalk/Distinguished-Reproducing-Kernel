namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic

/-- Largest witness numeral at an existential introduction, or zero
    when no such introduction occurs. The bound belongs to this tree. -/
def scTrace_leafWeight : NProof → Nat
  | .eq _ => 0
  | .neqClosed _ _ => 0
  | .conj p q => Nat.max (scTrace_leafWeight p) (scTrace_leafWeight q)
  | .disjLeft p _ => scTrace_leafWeight p
  | .disjRight _ q => scTrace_leafWeight q
  | .existsIntro _ n _ p => Nat.max n (scTrace_leafWeight p)
  | .allIntro _ p => scTrace_leafWeight p
termination_by structural p => p

mutual
  def scTrace_weight : TraceProof → Nat
    | .base p => scTrace_leafWeight p
    | .closedNotLess _ _ _ => 0
    | .conj p q => Nat.max (scTrace_weight p) (scTrace_weight q)
    | .disjLeft p _ => scTrace_weight p
    | .disjRight _ q => scTrace_weight q
    | .existsIntro _ n _ p => Nat.max n (scTrace_weight p)
    | .bounded _ _ _ _ ps => scTrace_weights ps
  termination_by structural p => p

  def scTrace_weights : List TraceProof → Nat
    | [] => 0
    | p :: ps => Nat.max (scTrace_weight p) (scTrace_weights ps)
  termination_by structural ps => ps
end

theorem scTrace_join {x y B : Nat} (h : x ≤ B) (k : y ≤ B) : Nat.max x y ≤ B := by
  change (if x ≤ y then y else x) ≤ B
  by_cases xy : x ≤ y
  · rw [if_pos xy]
    exact k
  rw [if_neg xy]
  exact h

theorem scTrace_split {x y B : Nat} (h : Nat.max x y ≤ B) : x ≤ B ∧ y ≤ B := by
  change (if x ≤ y then y else x) ≤ B at h
  by_cases xy : x ≤ y
  · rw [if_pos xy] at h
    exact ⟨Nat.le_trans xy h,h⟩
  rw [if_neg xy] at h
  exact ⟨h,Nat.le_trans ((Nat.le_total x y).resolve_left xy) h⟩

#print axioms scTrace_leafWeight
#print axioms scTrace_weight
#print axioms scTrace_weights
#print axioms scTrace_join
#print axioms scTrace_split
end Concise.ConstructiveScope
