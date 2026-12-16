
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker ConstructiveTraceChecker
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type} {Q : X → X → Prop} {e o d c : X} {K L : X → X → X → Prop}

/-- Only the columns indexed by the original arithmetic checker are tested.
    The upgrade concerns the one fixed upper endpoint. -/
def scBridge_test (Q : X → X → Prop) (e o d c : X) (K L : X → X → X → Prop) :=
  ∀ φ, formulaClosed φ = true → traceSupported φ = true →
    cq_lub Q e o (pg_range Q e o d K L (scOne_bit φ)) c →
      pg_reach Q e o (pg_range Q e o d K L (scOne_bit φ)) c

/-- Truth gives leastness. Approaching this endpoint is equivalent to
    exhibiting a checked derivation. -/
theorem scBridge_input (s : pg_spectrum Q e o d c K L)
    (φ : NFormula) (hc : formulaClosed φ = true) (hs : traceSupported φ = true)
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    cq_lub Q e o (pg_range Q e o d K L (scOne_bit φ)) c ∧
    (pg_reach Q e o (pg_range Q e o d K L (scOne_bit φ)) c ↔
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ) := by
  have a := pg_cases s (scOne_bit φ)
  refine ⟨a.1.mpr ?_,a.2.trans (scClean_code φ).symm⟩
  exact fun no => scClean_complete_weak φ hc hs ρ ht (fun p => no ((scClean_code φ).mp p))

theorem scBridge_iff (s : pg_spectrum Q e o d c K L) :
    scOne_complete ↔ scBridge_test Q e o d c K L := by
  constructor
  · intro completeProof φ hc hs lub
    have a := pg_cases s (scOne_bit φ)
    apply a.2.mpr
    exact (scClean_search_iff (fun _ => 0)).mp
      (fun ψ a b => completeProof ψ a b (fun _ => 0)) φ hc hs (a.1.mp lub)
  intro test φ hc hs ρ ht
  have a := scBridge_input s φ hc hs ρ ht
  exact a.2.mp (test φ hc hs a.1)

/-- A single solution suffices for the comparison. The equivalence
    does not discharge the premise that the test holds. -/
theorem scBridge_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o d c : X) (K L : X → X → X → Prop),
      Concise.ContactInput.edgeReturn Q ∧ rax_solution Q e K L ∧
      pg_spectrum Q e o d c K L ∧
      (scOne_complete ↔ scBridge_test Q e o d c K L) ∧
      (scOne_derivation ↔ scBridge_test Q e o d c K L) := by
  obtain ⟨X,_,K,L,_,_,e,o,d,c,_,_,_,_,h,_⟩ := pg_models
  have s := h.2.2.2.2.1.1
  have law := scBridge_iff s
  exact ⟨X,_,e,o,d,c,K,L,h.1,h.2.1,s,law,scOne_agree.trans law⟩

#print axioms scBridge_test
#print axioms scBridge_input
#print axioms scBridge_iff
#print axioms scBridge_closed
end Concise.ConstructiveScope
