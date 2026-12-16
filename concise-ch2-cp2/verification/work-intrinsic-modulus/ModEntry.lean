import ModDatum
import ModOrient
import ModNormalize
import ModLive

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

/-- On a model plane script reproduction supplies the full datum
    without a choice of representatives for arbitrary predicates. -/
theorem repeat_selection (F : Type) [Fld F] :
    let B := compactPoint (F:=F)
    let K := Entries B
    Repeat.Law K pe pf po →
      Flow.ClosedTable K ∧ ComplexOverFixed F ∧ SpinRoots B ∧ ConjugateReversals B ∧
        Boosts F ∧ Reproducing F ∧ SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x := by
  intro B K law
  have d := repeat_datum law
  have closed := ((Common.original K).mp ⟨_,_,_,d⟩).1
  have sel := from_closure closed
  have roots := (spin_selection F).mp sel
  obtain ⟨b,r⟩ := (boost_selection F).mp sel
  exact ⟨closed,sel,roots,(spin_conjugacy F).mp roots,b,r,RootCell.recovery B d⟩

/-- No operator premise. The original script law provides finite
    boosts and a common normalized skew operator in this model. -/
theorem repeat_pair (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    Repeat.Law K pe pf po →
    ∃ i : F, i*i = -𝟙 ∧ i† = -i ∧ FiniteTest (act i) ∧
      (∀ x, act i (act i x) = act (-𝟙) x) ∧
      (∀ x y, hh (act i x) y = -hh x (act i y)) ∧
      (∀ v x, compact (sm i v) x = act i (boost v x)) ∧
      (∀ (v : Pt F) x y, hh (boost v x) y = hh x (boost v y)) ∧
      (∀ v x y, hh (compact (sm i v) x) y = -hh x (compact (sm i v) y)) ∧
      CycleForms.Compatible (sm i) ∧
      ∀ u v w z x, compact (sm i u) (compact (sm i v) (compact (sm i w) (compact (sm i z) x))) =
        boost u (boost v (boost w (boost z x))) := by
  intro K law
  obtain ⟨J,t,n⟩ := (finite_selection F).mp ((repeat_selection F law).2.1)
  obtain ⟨_,i,_,_,sq,sk,_,test,good,change,square⟩ := finite_normalize t n
  exact ⟨i,sq,sk,test,square,scalar_skew sk,change,boost_self,fun _ => compact_skew _,
    good,four_products good⟩

theorem realization_selection (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    (∃ P e f i, RealizesKernel P e f i K) ↔
    Flow.ClosedTable K ∧ ComplexOverFixed F := by
  intro K
  have whole : WholeComparison K := comparison_one.mpr ⟨_,_,_,(ReflectionExamples.model_frame F).1⟩
  have eq := Probes.read_iff (Probes.entries_read (compactPoint (F:=F)))
  constructor
  · intro g
    have d := (eq.mpr ⟨whole,g⟩).1
    exact ⟨d,from_closure d⟩
  exact fun h => (eq.mp ⟨h.1,whole⟩).2

theorem recorded_modulus :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let claim := ∀ (D : Type) [Fld D],
      let T := Entries (compactPoint (F:=D))
      (∃ P e f i, RealizesKernel P e f i T) ↔ Flow.ClosedTable T ∧ ComplexOverFixed D
    VerifiedBit constructedTable claim ∧ VerifiedBit K claim ∧
      Range.Early constructedTable claim ∧ Range.Early K claim := by
  intro K claim
  have proof : claim := fun D _ => realization_selection D
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩

#print axioms repeat_selection
#print axioms repeat_pair
#print axioms realization_selection
#print axioms recorded_modulus
end Concise.FieldModel.Modulus
