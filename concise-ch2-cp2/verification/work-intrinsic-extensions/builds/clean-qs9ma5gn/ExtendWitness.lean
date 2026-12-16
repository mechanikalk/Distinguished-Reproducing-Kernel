import ExtendRelation

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Any persistent comparison with a nonzero argument recovers a
   meeting for the input. The contrapositive covers both argument orders. -/
theorem null_test (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    (¬ ∃ z, Intersects (Links K) e U z) ↔
    ∀ x y z, Redo K e U x y z → Origin (Links K) x ∧ Origin (Links K) y := by
  constructor
  · intro no x y z v
    exact ⟨(nonzero_input r.spine x).resolve_right (fun nx => no (redo_hit r v (.inl nx))),
      (nonzero_input r.spine y).resolve_right (fun ny => no (redo_hit r v (.inr ny)))⟩
  rintro empty ⟨_,hit⟩
  obtain ⟨z,w⟩ := Escape.table_value r e e
  exact r.spine.unit (empty e e z (redo_cover r run hit w)).1

theorem recorded_boundary :
    VerifiedBit Concise.FieldModel.constructedTable (
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ x y, F x y ≠ F y x) ∧
        (∀ U, ¬ RankTest.Readout F e o U) ∧ (∀ t, Extends F e o t) ∧ ¬ ∃ t, Copies F e o t) ∧
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        let K := Entries F
        let P := Links K
        LocalReturn F e f o ∧ WholeComparison K ∧ CentreRoots K ∧ GermInvariant K e o ∧
        (¬ ∃ t, Copies F e o t) ∧ (∀ t, ¬ Extends F e o t) ∧
        (∀ V, RankTest.Readout F e o V → ∀ x y z, Redo K e V x y z → F x y=z) ∧
        ∃ U, RankTest.Readout F e o U ∧
          (∀ k, Mark P e k → Agree K (PrefixRedo K e U k)) ∧
          (∀ x y z, Redo K e U x y z → Origin P x ∧ Origin P y) ∧
          (∀ t c x y, ¬ PairAt K e t U c x y) ∧ ¬ Agree K (Redo K e U))) := by
  apply Concise.FieldModel.verify_proof
  constructor
  · obtain ⟨_,F,e,f,o,l,asym,_,_,_,_,none,_⟩ := RankTest.twisted_table
    have r := (ReflectionTest.local_iff F).mp l
    refine ⟨_,_,_,_,_,l,asym,none,fun _ U u => (none U u).elim,?_⟩
    rintro ⟨t,h⟩
    obtain ⟨U,_,_,u,_⟩ := pair_exists r h
    exact none U u
  obtain ⟨whole,r,roots,_,germ,_,⟨U,tr,_,_,miss⟩,inv,_⟩ :=
    Concise.FieldModel.MotionModels.obstruction
  have d := r.source.diagonal.tests
  have read := (readout_iff _ r).mpr tr
  have run := (trace_iff d).mp tr
  let G := Concise.FieldModel.compactPoint (F:=Concise.FieldModel.Extension)
  have empty : ¬ ∃ z, Intersects (Links (Entries G)) Concise.ClaudeModel.pe U z := by
    intro hit
    obtain ⟨c,a,left⟩ := (simultaneous r run).mpr hit
    exact (miss c _ a r.spine.unit).1 left
  refine ⟨_,_,_,_,_,(ReflectionTest.local_iff _).mpr r,whole,roots,germ,?_,
    fun _ active => empty ((extends_iff _ r).mp active U read),?_,U,read,fun _ => finite_redo r run,
    (null_test r run).mp empty,fun t c x y a => (miss c _ x r.spine.unit).1 a.1,?_⟩
  · rintro ⟨t,h⟩
    exact inv ((rows_iff_invariant _ r).mp (pair_rows_all r h)).2.2
  · intro V v x y z
    have source := (axis_run d).mp ((trace_iff d).mp ((readout_iff _ r).mp v))
    exact redo_sound r (fun _ _ => Escape.at_most_one d ((germ_iff r).mp germ) source)
  intro eq
  exact empty ((redo_active r run).mp (fun x y z => (eq x y z).mp))

#print axioms null_test
#print axioms recorded_boundary
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
