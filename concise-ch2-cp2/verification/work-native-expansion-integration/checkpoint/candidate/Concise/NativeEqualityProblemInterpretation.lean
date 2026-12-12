import Concise.NativeEqualityProblemSemantics
import Concise.NativeUniquePairInterpretation

/-! Complete conditional equations interpreted in the existing native scalar
sections. All listed universals range over actual scalar sections, and equation
conclusions compare entire sections. General nonscalar sections remain outside
this scalar language. -/
noncomputable section
namespace Concise.NativeEqualityProblemInterpretation
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryPacket NativeGeometryInterpretation NativeUniquePairInterpretation
open NativeEqualityProblemCore

def NativeMatrix {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  NativeGuards t p.guards ∧ NativeEquations t p.premises →
    evalNativeTerm t p.left = evalNativeTerm t p.right

def NativeProblem {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  allNativeParameters p.parameters (NativeMatrix p) t

theorem matrix_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeMatrix p t ↔ NativeEqualityProblemSemantics.evalMatrix p (scalarValues t) := by
  unfold NativeMatrix NativeEqualityProblemSemantics.evalMatrix
  rw [guards_meaning, equations_meaning]
  apply imp_congr_right
  intro _
  constructor
  · intro h
    exact scalarSection_injective compact (by simpa only [term_meaning] using h)
  · intro h
    simpa only [term_meaning] using congrArg (scalarSection compact) h

theorem problem_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeProblem p t ↔ NativeEqualityProblemSemantics.evalProblem p (scalarValues t) :=
  parameters_meaning p.parameters (NativeMatrix p)
    (NativeEqualityProblemSemantics.evalMatrix p) (matrix_meaning p) t

theorem problem_packet_view {compact : Bool} (p : Problem) (s : (datum compact).State)
    (ρ : Nat → ℂ) (q n : Nat) :
    NativeProblem p (valuationView (packet s ρ q n)) ↔
      NativeEqualityProblemSemantics.evalProblem p ρ := by
  rw [valuationView_packet, problem_meaning, scalarValues_prepare]

end Concise.NativeEqualityProblemInterpretation
