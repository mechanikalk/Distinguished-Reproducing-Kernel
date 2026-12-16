import RowCircuit
import RowFixed
import CubicData
import RowAreaReturn
import CoordLiteral

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

open Concise.ContactInput (edgeReturn)
open Concise.CubicCheckerCore (Formula Proof Holds certificate formula certificate_accepted)
open Concise.CubicCheckerBridge (proof sentence checked_zero check_compatibility
  certificateFor certificateFor_iff sentence_closed threshold_zero)
open Concise.ConstructiveTraceChecker (infer)

/-- Data certified about the specified tree and its specified conclusion.
    The circuit and both formula interpretations are evaluated from the
    two link relations, without using the arithmetic truth predicate. -/
def sr_packet (K L : X → X → X → Prop) (e o : X) (p : Proof) (φ : Formula) :=
  infer (proof p) = some (sentence φ) ∧ scTrace_weight (proof p) = 0 ∧
    sr_gate (Links K) e o φ e ∧ sr_gate (Links L) e o φ e ∧
    ∀ σ, sr_formula (Links K) e o σ (sentence φ) ∧ sr_formula (Links L) e o σ (sentence φ)

theorem sr_packet_iff (w : rw_marked Q e o f M D P)
    (a : sr_agree (Links K) Q) (b : sr_agree (Links L) Q) (p : Proof) (φ : Formula) :
    sr_packet K L e o p φ ↔ Concise.CubicCheckerCore.check p φ = true := by
  constructor
  · exact fun h => (check_compatibility p φ).mp h.1
  intro h
  obtain ⟨ok,weight⟩ := checked_zero h
  have t := Concise.CubicCheckerCore.check_sound p φ h
  have ka := ((sr_gate_exact w a φ).2 e).mpr (rbit_one t)
  have lb := ((sr_gate_exact w b φ).2 e).mpr (rbit_one t)
  exact ⟨ok,weight,ka,lb,fun σ =>
    ⟨(sr_gate_unit w a φ σ).mp ka,(sr_gate_unit w b φ σ).mp lb⟩⟩

/-- This family of statements uses the same assignment-free sentence
    on either face. A unit output suffices to assemble a proof tree. -/
theorem sr_compile (w : rw_marked Q e o f M D P)
    (a : sr_agree (Links K) Q) (b : sr_agree (Links L) Q)
    (sol : rax_solution Q e K L) (φ : Formula) :
    (sr_gate (Links K) e o φ e ↔
      pure_record K (pure_record L (sr_packet K L e o (certificateFor φ) φ))) ∧
    (sr_gate (Links L) e o φ e ↔
      pure_record K (pure_record L (sr_packet K L e o (certificateFor φ) φ))) := by
  have recovers : pure_record K (pure_record L (sr_packet K L e o (certificateFor φ) φ)) ↔
      Holds φ := (au_both (rax_solution_iff.mp sol)).trans
        ((sr_packet_iff w a b (certificateFor φ) φ).trans (certificateFor_iff φ))
  have gate {R : X → X → Prop} (d : sr_agree R Q) : sr_gate R e o φ e ↔ Holds φ :=
    ((sr_gate_exact w d φ).2 e).trans ⟨fun h => h.2.mpr am_refl,fun h => rbit_one h⟩
  exact ⟨(gate a).trans recovers.symm,(gate b).trans recovers.symm⟩

/-- Replace only the target of the mixed coefficient calculation. -/
def sr_five : Formula :=
  .equal (Concise.CubicCheckerCore.countTerm (1,1) Concise.CompactCubicCore.expanded) (.lit 5)

theorem sr_five_false : ¬ Holds sr_five := by
  intro h
  have yes : Concise.CubicCheckerCore.checkClosed
      (Concise.CubicCheckerCore.countTerm (1,1) Concise.CompactCubicCore.expanded) (.lit 5) = true :=
    decide_eq_true (show Concise.CubicCheckerCore.evalTerm
      (Concise.CubicCheckerCore.countTerm (1,1) Concise.CompactCubicCore.expanded) =
      Concise.CubicCheckerCore.evalTerm (.lit 5) from h)
  exact Bool.noConfusion (Concise.CubicCheckerCore.wrong_mixed_coefficient_rejected.symm.trans yes)

/-- The scope of the folded result includes the actual historical tree,
    a rejected calculation, and the rule for every core certificate. -/
def sr_report (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  edgeReturn Q ∧ rax_solution Q e K L ∧
  sr_packet K L e o certificate formula ∧
  (∀ ρ, scThreshold ρ (sentence formula) 0 = true) ∧
  sr_gate (Links K) e o sr_five o ∧ sr_gate (Links L) e o sr_five o ∧
  (¬ ∃ p, pure_record K (pure_record L (sr_packet K L e o p sr_five))) ∧
  (∀ φ z, (sr_gate (Links K) e o φ z ↔ ReadsBit K (Holds φ) z) ∧
          (sr_gate (Links L) e o φ z ↔ ReadsBit L (Holds φ) z)) ∧
  (∀ φ, (sr_gate (Links K) e o φ e ↔
      pure_record K (pure_record L (sr_packet K L e o (certificateFor φ) φ))) ∧
    (sr_gate (Links L) e o φ e ↔
      pure_record K (pure_record L (sr_packet K L e o (certificateFor φ) φ)))) ∧
  (∀ ψ, Supported ψ → formulaRegisters ψ = [] → sr_search Q e o K L ψ) ∧
  ∀ (ψ : NFormula), formulaRegisters ψ = [] → ∀ σ ρ,
    (sr_formula (Links K) e o σ ψ ↔ numberFormula ρ ψ) ∧
    (sr_formula (Links L) e o σ ψ ↔ numberFormula ρ ψ)

theorem sr_solution (sol : rax_solution Q e K L) : ∃ o, sr_report Q e o K L := by
  have s := rax_solution_iff.mp sol
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp s
  obtain ⟨a,b⟩ := sr_faces w k l
  have edge := ce_rows.mpr (rax_input.mpr ⟨e,K,L,sol⟩)
  refine ⟨o,edge,sol,(sr_packet_iff w a b certificate formula).mpr certificate_accepted,
    fun ρ => (threshold_zero ρ formula).mpr Concise.CubicCheckerCore.certified_formula,
    ((sr_gate_exact w a sr_five).2 o).mpr (rbit_zero w sr_five_false),
    ((sr_gate_exact w b sr_five).2 o).mpr (rbit_zero w sr_five_false),
    ?_,?_,sr_compile w a b sol,sr_search_build w a b,?_⟩
  · rintro ⟨p,h⟩
    exact sr_five_false (Concise.CubicCheckerCore.check_sound p _
      ((sr_packet_iff w a b p sr_five).mp ((au_both s).mp h)))
  · intro φ z
    have both := rbit_both (Z := Holds φ) (x := z) w k l
    exact ⟨((sr_gate_exact w a φ).2 z).trans both.1.symm,
      ((sr_gate_exact w b φ).2 z).trans both.2.symm⟩
  intro ψ hc σ ρ
  exact ⟨sr_closed w a ψ hc σ ρ,sr_closed w b ψ hc σ ρ⟩

/-- A single contact premise supplies the tables and the arithmetic
    report. Every finite nesting of either recording operation preserves it. -/
theorem sr_return (input : edgeReturn Q) :
    ∃ e o K L, sr_report Q e o K L ∧
      ∀ T, pure_chain K L (sr_report Q e o K L) T → T := by
  obtain ⟨e,K,L,s⟩ := rax_input.mp (ce_rows.mp input)
  obtain ⟨o,h⟩ := sr_solution s
  exact ⟨e,o,K,L,h,rax_register _ h X Q e K L s⟩

#print axioms sr_packet
#print axioms sr_packet_iff
#print axioms sr_compile
#print axioms sr_five
#print axioms sr_five_false
#print axioms sr_report
#print axioms sr_solution
#print axioms sr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
