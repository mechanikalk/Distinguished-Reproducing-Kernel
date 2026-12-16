set_option autoImplicit false
set_option linter.unusedVariables false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint

/-- Rename just the unused existential register. Every literal stays fixed. -/
def scBound_form (k : Nat) : NFormula := .existsReg k (.equal (.lit 0) (.lit 0))

theorem scBound_witness (k : Nat) :
    formulaClosed (scBound_form k) = true ∧ traceSupported (scBound_form k) = true ∧
    (∀ ρ, numberFormula ρ (scBound_form k)) ∧
    (∃ t : TraceProof, infer t = some (scBound_form k)) ∧
    ∃ n, scOne_bit (scBound_form k) n = true := by
  have valid (ρ) : numberFormula ρ (scBound_form k) := ⟨0,rfl⟩
  have t := scFin_complete (fun _ => 0) (scBound_form k) rfl
    (.existsReg k (.equal _ _)) (valid _)
  exact ⟨rfl,rfl,valid,t,(scClean_code _).mp t⟩

def scBound_records {X : Type} (K : X → X → X → Prop) (φ : NFormula) :=
  fun (ρ : Nat → Nat) (n : Nat) => fold_record K n (numberFormula ρ φ)

theorem scBound_same {X : Type} (K : X → X → X → Prop) (i j : Nat) :
    scBound_records K (scBound_form i) = scBound_records K (scBound_form j) := rfl

theorem scBound_present {X : Type} (K : X → X → X → Prop) (w : WholeComparison K)
    (k : Nat) (ρ : Nat → Nat) (n : Nat) :
    scBound_records K (scBound_form k) ρ n :=
  contact_register _ ((scBound_witness k).2.2.1 ρ) X K w n

theorem scBound_late (N : Nat) :
    ∃ M, ∀ k, M ≤ k → ∀ n, n ≤ N → scOne_bit (scBound_form k) n = false := by
  have fresh (n : Nat) : ∃ M, ∀ k, M ≤ k → scOne_bit (scBound_form k) n = false := by
    cases e : ConstructiveCodecs.decodeTraceProof n with
    | none =>
      refine ⟨0,fun k _ => ?_⟩
      unfold scOne_bit ConstructiveCodecs.checkTraceProofCode
      rw [e]
    | some p =>
      let read : Option NFormula → Nat := fun t =>
        Option.casesOn (motive := fun _ => Nat) t 0 (fun f =>
          NFormula.casesOn (motive := fun _ => Nat) f
            (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun k _ => k))
      refine ⟨(read (infer p)).succ,?_⟩
      intro k le
      cases bit : scOne_bit (scBound_form k) n with
      | false => rfl
      | true =>
        obtain ⟨q,d,hq⟩ := scOne_decode _ _ bit
        have pq : p = q := Option.some.inj (e.symm.trans d)
        subst q
        have same : read (infer p) = k := congrArg read hq
        rw [same] at le
        exact (Nat.lt_irrefl k le).elim
  induction N with
  | zero =>
    obtain ⟨M,all⟩ := fresh 0
    exact ⟨M,fun k le n z => by rw [Nat.eq_zero_of_le_zero z]; exact all k le⟩
  | succ N ih =>
    obtain ⟨M,prev⟩ := ih
    obtain ⟨L,next⟩ := fresh N.succ
    refine ⟨M+L,?_⟩
    intro k le n lim
    rcases Nat.eq_or_lt_of_le lim with rfl|lt
    · exact next k (Nat.le_trans (Nat.le_add_left _ _) le)
    exact prev k (Nat.le_trans (Nat.le_add_right _ _) le) n (Nat.le_of_lt_succ lt)

/-- Even an arbitrary multivalued observer defined only on recorded true inputs
    cannot supply sound finite bounds on codes from semantic records alone. -/
theorem scBound_obstruction {X : Type} (K : X → X → X → Prop)
    (B : ((Nat → Nat) → Nat → Prop) → Nat → Prop)
    (defined : ∃ N, B (scBound_records K (scBound_form 0)) N) :
    ¬ ∀ φ, formulaClosed φ = true → traceSupported φ = true →
      (∀ ρ, numberFormula ρ φ) → (∃ t : TraceProof, infer t = some φ) →
      ∀ N, B (scBound_records K φ) N → ∃ n, n ≤ N ∧ scOne_bit φ n = true := by
  intro sound
  obtain ⟨N,b⟩ := defined
  obtain ⟨k,late⟩ := scBound_late N
  obtain ⟨hc,hs,ht,hp,_⟩ := scBound_witness k
  obtain ⟨n,le,accepted⟩ := sound _ hc hs ht hp N b
  exact Bool.noConfusion ((late k Nat.le.refl n le).symm.trans accepted)

#print axioms scBound_form
#print axioms scBound_witness
#print axioms scBound_records
#print axioms scBound_same
#print axioms scBound_present
#print axioms scBound_late
#print axioms scBound_obstruction
end Concise.ConstructiveScope
