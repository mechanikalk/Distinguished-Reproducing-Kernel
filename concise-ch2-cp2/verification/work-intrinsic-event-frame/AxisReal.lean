import TurnAdjoint

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.ScriptCheck
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
open NativeIncidencePlane (Origin)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Continuity OrbitPlane OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes MotionTest Temperature Release PhaseGrowth

theorem real_history :
    let B := compactPoint (F:=Euclid.Line)
    let K := Entries B
    ReturnsAt K pe pf po ∧ Partners K (Dual Q pe false) pe pf po ∧
    WholeComparison K ∧ IntrinsicChart K pe pf po ∧ PointLogic K ∧
    Expands K K ∧ VerifiedBit K (Expands K K) ∧ History.Continues K pe pf po ∧
    (∀ x, (¬ Vanishes K pe pf x) ↔ Origin (Links K) x) ∧
    Range.Unique K ∧ Range.Early K (Range.Unique K) ∧
    SymmetricReturn B ∧ Boosts Euclid.Line ∧
    (∀ (v : Pt Euclid.Line) x y, hh (boost v x) y = hh x (boost v y)) ∧
    (∀ (v : Pt Euclid.Line) x y, hh (compact v x) y = -hh x (compact v y)) ∧
    (¬ ∃ u v, Cycle.OrthogonalOutputs K u v) ∧
    (¬ ∃ a b c, Repeat.Law K a b c) ∧
    ¬ ∃ a b c i j, ReturnsAt K a b c ∧ Projective.star (Links K) a i j ∧ Links K i j := by
  intro B K
  obtain ⟨r,dual,w,chart,logic,g,v,_⟩ := growing_pair Euclid.Line
  have u := real_unique.2.1
  have no := (no_real_products Euclid.stable).2.2
  refine ⟨r,dual,w,chart,logic,g,v,History.persistence r,fun _ => apex r Euclid.line_mark_bound,
    u,(Range.early_iff r _).mpr u,(PhaseGrowth.symmetric_iff _).mpr (fixed_line Euclid.stable).1,
    Modulus.real_obstruction.2.1,boost_self,compact_skew,no,?_,?_⟩
  · rintro ⟨a,b,c,p⟩
    obtain ⟨h,s,_⟩ := (Repeat.criterion K).mp p
    exact no ((Cycle.roots h).mpr (Repeat.roots h s))
  rintro ⟨a,b,c,i,j,h,s,ij⟩
  have d := h.source.diagonal.tests
  exact no ((Cycle.roots h).mpr ((centre_roots_iff h.source).mpr
    (phase_tests_iff.mpr ⟨d,i,(generator_edge d).mpr ⟨j,s,ij⟩⟩)))

#print axioms real_history
end Concise.FieldModel.ScriptCheck
