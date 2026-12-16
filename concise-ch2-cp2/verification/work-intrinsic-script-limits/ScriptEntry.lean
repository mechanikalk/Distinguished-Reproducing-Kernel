import ScriptColumn
import ScriptSearch
import ModCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)

/-- One pair works for every measurement at the original marks. -/
theorem script_selection (p : Repeat.Law K e f o) :
    ∃ i j, ReturnsAt K e f o ∧ FixedRoots (Links K) e f ∧
      Cycle.OrthogonalOutputs K i j ∧ i≠j ∧
      (∃ D, CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) ∧ D e i) ∧
      ∀ L, OrbitMeasure K L → RatioArithmetic L ∧ Agree (Reconstruction L) K ∧
        (∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧ DrawFormulas L i ∧ DrawFormulas L j ∧
        ∀ n, DrawNorm L n ↔ ∃ b, DrawReal L b ∧ DrawRead L DrawMultiply b b n := by
  obtain ⟨law,h,_⟩ := (Repeat.criterion K).mp p
  obtain ⟨i,j,test⟩ := (Cycle.roots law).mpr (Repeat.roots law h)
  have roots := script_roots p
  have whole := datum_full law.datum
  refine ⟨i,j,law,roots,test,(Cycle.orientations law test).1,
    (Cycle.central law).mp ⟨j,test⟩,?_⟩
  intro L measure
  obtain ⟨ar,eq,_⟩ := whole.ratios.2 L (whole.positive_graph.mpr measure)
  obtain ⟨_,all,first,second⟩ := RootCell.orientations law test measure
  exact ⟨ar,eq,all,first,second,(measured_roots law measure).mp roots⟩

theorem script_cells {B : X → X → X} (p : Repeat.Law (Entries B) e f o) :
    SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x := by
  obtain ⟨_,_,law,roots,test,_⟩ := script_selection p
  exact ⟨(RootCell.symmetric_iff B law).mpr roots,distinct_cells law test⟩

theorem fold_cells {B : X → X → X} (p : Repeat.Law (Entries B) e f o) :
    let T := Entries B
    let P := SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x
    VerifiedBit T P ∧ Range.Early T P := by
  intro T P
  have w := datum_full ((Repeat.criterion T).mp p).1.datum
  exact ⟨Release.record P (script_cells p) _ _ w,Range.record_early P (script_cells p) _ _ w⟩

open Range Growth Release Temperature in
theorem temperature_search (p : Repeat.Law K e f o) :
    (∀ S : X → Prop, (∃ y, S y) → (∀ y a, S y → K y y a → S a) →
      ∀ B : X → Prop, Batch B → ∃ m, S m ∧ ∀ x, B x → ∃ w u, Weight K e f x 2 w ∧
        Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) ↔
      ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true :=
  (Range.unique_diagonal ((Repeat.criterion K).mp p).1).symm.trans (unique_search p)

open Concise.FieldModel in
theorem recorded_script :
    let T := Entries (compactPoint (F:=Euclid.Complex))
    let claim := ∀ (Y : Type) (M : Y → Y → Y → Prop) (a b c : Y),
      Repeat.Law M a b c → FixedRoots (Links M) a b
    VerifiedBit constructedTable claim ∧ VerifiedBit T claim ∧
      Range.Early constructedTable claim ∧ Range.Early T claim := by
  intro T claim
  have proof : claim := fun _ _ _ _ _ p => script_roots p
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩


/-- A three-cell test at the unit is equivalent to the total, preserving
    skew exchange on the entire carrier, for this exact scalar t. -/
theorem column_operator (law : ReturnsAt K e f o) (t : X) :
    let Q := Links K
    let A := TurnExchange Q e f t
    (∃ v z, K z e t ∧ K e z v ∧ K t v o) ↔
      (∀ x, ∃ y, A x y) ∧
      (∀ a b c d r, A a b → A c d → (K a c r ↔ K b d r)) ∧
      ∀ a b c d r s, A a b → A c d → Projective.pairing Q e b c r →
        Projective.pairing Q e a d s → Plus Q e f r s o := by
  intro Q A
  refine Iff.trans ?_ ((Cycle.phase_iff law).trans (exchange_operator law))
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,(Cycle.output_iff law).mpr ((Cycle.loop_iff law).mp h)⟩
  rintro ⟨v,h⟩
  exact ⟨v,(Cycle.loop_iff law).mpr ((Cycle.output_iff law).mp h)⟩

#print axioms script_selection
#print axioms script_cells
#print axioms fold_cells
#print axioms temperature_search
#print axioms recorded_script
#print axioms column_operator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
