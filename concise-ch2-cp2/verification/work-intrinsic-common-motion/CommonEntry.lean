import CommonSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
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
namespace Euclid

/- All finite tests return every comparison. The intersection of all
   full responses still has an entry, but every permutation preserving
   the original table fixes its only first input. -/
theorem failed_common :
    let K := Entries (compactPoint (F:=Complex))
    let S := Shared K pe
    Reporting K pe po ∧ LocalEdges K pe pf ∧ OrbitEquation K pe pf po ∧
    (∀ U, Script (Links K) pe U → ∀ k, Mark (Links K) pe k →
      Agree K (PrefixRedo K pe U k)) ∧
    (∀ x y z, S x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
    (∃ D, Corresponds D S S ∧ ¬ Corresponds D K K) ∧
    (¬ Moving K pe pf) ∧ ¬ ∃ e f o, DatumTest K e f o := by
  intro K S
  obtain ⟨h,t,g,_,⟨U,s,_,cell,_⟩,bad⟩ := failed_edges
  have r := (ReflectionExamples.model_frame Complex).1
  have small (x y z) (v : S x y z) := (cell x y z).mp (v U s)
  have all (x y z) : S x y z ↔ x=po ∧ y=po ∧ z=pe := by
    refine ⟨small x y z,?_⟩
    rintro ⟨rfl,rfl,rfl⟩ _ sc
    exact Common.centre r sc
  obtain ⟨D,c,m,_,z,u,_,no⟩ := Common.bad_swap r (EdgeTest.old_focus r h)
  refine ⟨Common.unpair r (EdgeTest.old_focus r h),t,g,fun _ sc _ mk => finite_agreement r sc mk,
    all,⟨D,(tiny_symmetry small c m z u).2,no⟩,?_,
    fun ⟨e,f,o,p⟩ => bad ⟨e,f,o,(Common.edges.mp p).1⟩⟩
  rintro ⟨J,_,onto,_,pres,x,a,b,w,ne⟩
  have bridge := ((graph_iff r).mp (graph_action onto pres)).1
  have origin := (small _ _ _ w).1.symm ▸ r.spine.origin
  have jx : Origin (Links K) (J x) := (bridge.origin (x:=x) (show J x = J x from rfl)).mp origin
  exact ne ((r.spine.pin jx).trans (r.spine.pin origin).symm)

theorem recorded_common :
    let result := ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
      DatumTest K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
        TwinRepresentative (Links K) e f ∧
        ∀ U, Script (Links K) e U → Agree K (Redo K e U)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Common.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_common
#print axioms recorded_common
end Euclid
end Concise.FieldModel
