import SearchCore
import ProbeModels

/- This optional comparison uses the geometric modules. SearchCore itself
   is independent of those modules. -/
set_option autoImplicit false

namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTraceChecker
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type} {Q : X → X → Prop} {e o d c : X} {K L : X → X → X → Prop}

/-- The index advances exactly while the reading is low. Even for an
    arbitrary stream, every reading above the separator yields the first hit. -/
theorem scStage_turn (s : pg_spectrum Q e o d c K L) (b : Nat → Bool)
    (j : Nat) (x : X) (p : pg_sample Q e o d K L b j x) :
    (ro_less Q e o d x ↔ scTurn b j ≤ j) ∧
    (ro_less Q e o d x → scLeast b (scTurn b j)) ∧
    (¬ ro_less Q e o d x → scTurn b j = j.succ) := by
  have gate := (s.2.2.2 b).2.2.2.2.1 j x p
  rcases scTurn_cases b j with ⟨shift,ahead⟩|⟨le,least⟩
  · have low : ¬ ro_less Q e o d x := by
      intro high
      obtain ⟨i,ij,t⟩ := gate.mp high
      exact Nat.not_succ_le_self j (Nat.le_trans (ahead i t) ij)
    have gt : ¬ scTurn b j ≤ j := fun h => Nat.not_succ_le_self j (shift ▸ h)
    exact ⟨⟨fun h => False.elim (low h),fun h => False.elim (gt h)⟩,
      fun h => False.elim (low h),fun _ => shift⟩
  have high := gate.mpr ⟨_,le,least.1⟩
  exact ⟨⟨fun _ => le,fun _ => high⟩,fun _ => least,fun h => False.elim (h high)⟩

theorem scStage_unique (s : pg_spectrum Q e o d c K L) (b : Nat → Bool)
    (j : Nat) (x : X) (p : pg_sample Q e o d K L b j x) (high : ro_less Q e o d x) :
    let m := scTurn b j
    (∀ n, scTurn b n = n ↔ n = m) ∧ ∀ start, scIter b start m.succ = m := by
  have least := (scStage_turn s b j x p).2.1 high
  have f := (scTurn_fixed b _).mpr least
  refine ⟨?_,scTurn_converges least⟩
  intro n
  exact ⟨fun g => scLeast_unique ((scTurn_fixed b n).mp g) least,
    fun e => (congrArg (scTurn b) e).trans (f.trans e.symm)⟩

/-- With increasing tests, the current test records the entire prefix. -/
theorem scStage_signal (s : pg_spectrum Q e o d c K L) (φ : NFormula) (hs : Supported φ)
    (j : Nat) (x : X)
    (p : pg_sample Q e o d K L (scThreshold (fun _ => 0) φ) j x) :
    ro_less Q e o d x ↔ scThreshold (fun _ => 0) φ j = true := by
  have gate := (s.2.2.2 (scThreshold (fun _ => 0) φ)).2.2.2.2.1 j x p
  apply gate.trans
  constructor
  · rintro ⟨i,ij,t⟩
    exact scThreshold_grows _ φ hs ij t
  exact fun t => ⟨j,Nat.le_refl _,t⟩

/-- An individual reading above the separator gives a proof with a bound
    on every existential introduction, including those inside base proofs. -/
theorem scStage_read (s : pg_spectrum Q e o d c K L) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (j : Nat) (x : X)
    (p : pg_sample Q e o d K L (scThreshold (fun _ => 0) φ) j x) :
    ro_less Q e o d x ↔ ∃ t : TraceProof, infer t = some φ ∧ scTrace_weight t ≤ j :=
  (scStage_signal s φ hs j x p).trans (scThreshold_bounded _ φ hs hc j)

/-- Once a proof exists, a single minimum-weight proof determines every
    stage. No choice of representatives for the readings is required. -/
theorem scStage_best (s : pg_spectrum Q e o d c K L) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (hit : ∃ t : TraceProof, infer t = some φ) :
    ∃ t : TraceProof, infer t = some φ ∧
      (∀ u, infer u = some φ → scTrace_weight t ≤ scTrace_weight u) ∧
      ∀ j x, pg_sample Q e o d K L (scThreshold (fun _ => 0) φ) j x →
        (ro_less Q e o d x ↔ scTrace_weight t ≤ j) := by
  obtain ⟨t,ok,tests,least⟩ := scThreshold_best φ hs hc ((scThreshold_trace φ hs hc).mpr hit)
  exact ⟨t,ok,least,fun j x p => (scStage_signal s φ hs j x p).trans (tests _ j)⟩

/-- Only the ranges generated from closed supported formulas enter this rule. -/
def scStage_rule (Q : X → X → Prop) (e o d c : X) (K L : X → X → X → Prop) :=
  ∀ φ, Supported φ → formulaRegisters φ = [] →
    cq_lub Q e o (pg_range Q e o d K L (scThreshold (fun _ => 0) φ)) c →
    pg_reach Q e o (pg_range Q e o d K L (scThreshold (fun _ => 0) φ)) c

theorem scStage_input (s : pg_spectrum Q e o d c K L) (φ : NFormula) (hs : Supported φ)
    (hc : formulaRegisters φ = []) (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    cq_lub Q e o (pg_range Q e o d K L (scThreshold (fun _ => 0) φ)) c ∧
    (pg_reach Q e o (pg_range Q e o d K L (scThreshold (fun _ => 0) φ)) c ↔
      ∃ t : TraceProof, infer t = some φ) := by
  have a := pg_cases s (scThreshold (fun _ => 0) φ)
  exact ⟨a.1.mpr (scThreshold_possible φ hs hc ρ ht),a.2.trans (scThreshold_trace φ hs hc)⟩

theorem scStage_exact (s : pg_spectrum Q e o d c K L) :
    scOne_complete ↔ scStage_rule Q e o d c K L := by
  apply scThreshold_complete.trans
  constructor
  · intro solve φ hs hc lub
    have a := pg_cases s (scThreshold (fun _ => 0) φ)
    exact a.2.mpr (solve φ hs hc (a.1.mp lub))
  intro step φ hs hc nn
  have a := pg_cases s (scThreshold (fun _ => 0) φ)
  exact a.2.mp (step φ hs hc (a.1.mpr nn))

theorem scStage_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o d c : X) (K L : X → X → X → Prop),
      Concise.ContactInput.edgeReturn Q ∧ rax_solution Q e K L ∧
      pg_spectrum Q e o d c K L ∧
      (scOne_complete ↔ scStage_rule Q e o d c K L) ∧
      (scOne_derivation ↔ scStage_rule Q e o d c K L) := by
  obtain ⟨X,_,K,L,_,_,e,o,d,c,_,_,_,_,h,_⟩ := pg_models
  have s := h.2.2.2.2.1.1
  have law := scStage_exact s
  exact ⟨X,_,e,o,d,c,K,L,h.1,h.2.1,s,law,scOne_agree.trans law⟩

#print axioms scStage_turn
#print axioms scStage_unique
#print axioms scStage_signal
#print axioms scStage_read
#print axioms scStage_best
#print axioms scStage_rule
#print axioms scStage_input
#print axioms scStage_exact
#print axioms scStage_closed
end Concise.ConstructiveScope
