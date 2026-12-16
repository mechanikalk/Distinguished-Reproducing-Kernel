import JointClosureHeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.JointExamples
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

open SectionBalance SectionLimit Temperature
open NativeIncidencePlane (Power)
variable {X : Type} {K : X → X → X → Prop} {P : X → X → Prop} {S : X → F → Prop}
variable {e f o l m n i j k v r p : X}

open Ordered PolarLift Release RootCell

open ScriptSign Positive PositiveExamples PositiveModel

open Joint

/-- A single closed example satisfies the positive average, central
    subdivision, sharp shell threshold, radial uniqueness and the
    obstruction to freezing. The odd/even test still fails at the unit. -/
theorem joint_closure_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ WholeComparison K ∧
      Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      positive_return K e f ∧ ordered_grows K e ∧ ordered_cycle K ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (¬ ∃ S : X → Prop, (∃ x, S x) ∧
        (∀ x, S x → ¬ Temperature.Vanishes K e f x) ∧
        ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      ¬ script_sign_history K ∧ ¬ VerifiedBit K (script_sign_history K) := by
  obtain ⟨D,inst,uniq,cx,rep,_,_,x,_,sq,nx,nn⟩ := phase_without_totality
  let K := Entries (compactPoint (F:=D))
  have law : ReturnsAt K pe pf po := (ReflectionExamples.model_frame D).1
  have whole := datum_full law.datum
  have s := polar_model_axis D
  have roots := OrderedExamples.ordered_model_roots law s cx
  obtain ⟨a,_,aa⟩ := (polar_half_iff D).mpr cx (-𝟙) (by fring)
  have phase := (RankTest.model_centre D).mpr ⟨a,aa,forced_skew aa⟩
  have grow := ordered_expand_all law ((ordered_expansion law).mpr ⟨roots,phase⟩)
    law.spine.unit
  have miss : ¬ ∃ w, Temperature.Response K pe pf pe 3 2 w := by
    intro response
    obtain ⟨p,cp,pp⟩ := (polar_heat_three pe).mp
      ((polar_heat_response law s (rows_graph_marks law.spine s).1).mp response)
    rcases square_cases (pp.trans sq.symm) with pos|neg
    · exact nx (pos ▸ cp)
    exact nn (neg ▸ cp)
  have no := fun h => miss (((script_sign_classify law).mp h).2 pe)
  refine ⟨_,_,_,_,_,law,whole,uniq,Release.expands whole (fun _ _ _ => Iff.rfl),
    History.persistence law,positive_model_return rep,grow,(ordered_cycle_iff law).mpr phase,
    fun _ _ => Temperature.sharp law,Temperature.incompatible law,?_,?_,no,
    fun bit => no ((law.source.verified _).mp bit)⟩
  · intro y n
    obtain ⟨w,wt,_⟩ := Temperature.weight law y (n+2)
    exact ⟨w,(Temperature.represented law).mpr wt⟩
  intro n m w response
  obtain ⟨_,_,cell,_⟩ := rises law pe
  exact miss ((ordered_heat_cell law cell).mpr (joint_closure_root law cell response))

#print axioms joint_closure_gap
end Concise.FieldModel.JointExamples
