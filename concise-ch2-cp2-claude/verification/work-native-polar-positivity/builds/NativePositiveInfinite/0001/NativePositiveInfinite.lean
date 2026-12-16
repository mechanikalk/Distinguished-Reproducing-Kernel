import NativePositiveTable

/-! The unbounded family adds one instruction for each new address.
All of its premises lie strictly below the new output. The original
seventeen addresses still determine every supported interpretation. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Interpretation Holds)
variable {V W : Interpretation} {r : Rule}

def Listed (r : Rule) : Prop :=
  r ∈ extended ∨ ∃ n, 20 ≤ n ∧ r=(Before n,n)

def InfiniteEquation (V : Interpretation) : Prop :=
  ∀ j, V j ↔ ∃ r, Listed r ∧ r.2=j ∧ Holds V r.1

theorem listed_proper (hr : Listed r) : r.2 ∉ r.1 := by
  rcases hr with g|⟨n,_,rfl⟩
  · exact extended_proper r g
  · exact fun t => Nat.lt_irrefl n (before_iff.mp t)

theorem listed_cover (n : Nat) : ∃ r, Listed r ∧ r.2=n := by
  rcases Nat.lt_or_ge n 20 with lt|ge
  · obtain ⟨r,hr,eq⟩ := extended_indexed.cover n lt
    exact ⟨r,.inl hr,eq⟩
  · exact ⟨(Before n,n),.inr ⟨n,ge,rfl⟩,rfl⟩

#print axioms Listed
#print axioms InfiniteEquation
#print axioms listed_proper
#print axioms listed_cover
end Concise.NativeIncidenceDiagram.LocalBook
