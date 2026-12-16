import ModEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]
open ClaudeModel.SixPhase
open PhaseGrowth
variable {i : Pt F}

/-- The two generator signs coexist on a real model. The only J
    compatible with the finite test there is the zero map. -/
theorem real_obstruction :
    let K := Entries (compactPoint (F:=Euclid.Line))
    ReturnsAt K pe pf po ∧ Boosts Euclid.Line ∧
    (∀ (v : Pt Euclid.Line) x y, hh (boost v x) y = hh x (boost v y)) ∧
    (∀ (v : Pt Euclid.Line) x y, hh (compact v x) y = -hh x (compact v y)) ∧
    ∀ J : P3 Euclid.Line → P3 Euclid.Line, FiniteTest J → ∀ x, J x = (𝟘,po) := by
  intro K
  refine ⟨(ReflectionExamples.model_frame _).1,
    (boosts_iff _).mpr (fixed_line Euclid.stable).1,boost_self,compact_skew,?_⟩
  intro J t x
  obtain ⟨c,sk,all⟩ := finite_scalar t
  have z := skew_zero ((Euclid.stable c).symm.trans sk)
  rw [all,z]
  exact Prod.ext (zero_mul _) (Prod.ext (zero_mul _) (zero_mul _))

/-- The countable complex model realizes the common nonzero operator
    and its full product law even though the script law fails. -/
theorem complex_witness :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    WholeComparison K ∧ ¬Repeat.Law K pe pf po ∧
    ∃ i : Euclid.Complex, i*i = -𝟙 ∧ i† = -i ∧ FiniteTest (act i) ∧
      CycleForms.Compatible (sm i) ∧
      (∀ x y, hh (act i x) y = -hh x (act i y)) ∧
      ∀ v x, compact (sm i v) x = act i (boost v x) := by
  intro K
  have sel : ComplexOverFixed Euclid.Complex := complexification _ Euclid.stable
  obtain ⟨J,t,n⟩ := (finite_selection _).mp sel
  obtain ⟨_,i,_,_,sq,sk,_,test,good,dual,_⟩ := finite_normalize t n
  exact ⟨growing_incomplete.1,growing_incomplete.2.2.2.2.2.2,i,sq,sk,test,good,scalar_skew sk,dual⟩

#print axioms real_obstruction
#print axioms complex_witness
end Concise.FieldModel.Modulus
