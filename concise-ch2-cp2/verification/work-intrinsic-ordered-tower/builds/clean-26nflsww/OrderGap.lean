import OrderCopy
import OrderCut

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
namespace Mesh
variable {F : Type} [Fld F]

variable {X : Type} {e f o t : X}

theorem meets_every (G : X → X → X) (test : RealAxis.FiniteTest G e f o) :
    let P := Links (Entries G)
    ∀ U, PairedRun P e f U → ∃ z, Intersects P e U z := by
  intro P U run
  have r := (ReflectionTest.local_iff G).mp test.1
  obtain ⟨t,cp⟩ := test.2.1
  have st := (RealAxis.finite_iff_stationary G r cp).mp test.2.2
  have ext := (RealAxis.stationary_iff_extends G r cp).mp st
  have d := r.source.diagonal.tests
  exact (extends_iff G r).mp ext U ((readout_iff G r).mpr
    ((MotionTest.trace_iff d).mpr ((axis_run d).mpr run)))

/- The scalar consequence holds for an arbitrary sequence, even if no
   encoding is available. The avoiding run is built before using the test. -/
theorem escapes_every_list (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x)) :
    letI := Cplx.field fix
    let G := compactPoint (F:=Cplx F)
    RealAxis.FiniteTest G pe pf po → ∀ v : Nat → F, ∃ a, ∀ n, a ≠ v n := by
  letI := Cplx.field fix
  intro G test v
  obtain ⟨U,run,avoid⟩ := outside fix dec (ReflectionExamples.model_frame (Cplx F)).2 v
  obtain ⟨x,meet⟩ := meets_every G test U run
  exact ⟨x.1.re,avoid x meet⟩

/- At the particular input (e,e) one and the same value is present at
   every finite cutoff. No persistent recomputation can supply it. -/
theorem gap_of_miss (G : X → X → X) (r : ReturnsAt (Entries G) e f o)
    (cp : Copies G e o t) {U : X → X → Prop}
    (run : PairedRun (Links (Entries G)) e f U)
    (miss : ¬ ∃ x, Intersects (Links (Entries G)) e U x) :
    let K := Entries G
    let P := Links K
    ¬ RealAxis.FiniteTest G e f o ∧ ¬ RealAxis.FiniteCentres P e ∧
    ¬ RealAxis.Stationary P e ∧ (∀ s, ¬ Extends G e o s) ∧
    ¬ Flow.ClosedTable K ∧ (¬ ∃ R a b c, RealizesKernel R a b c K) ∧
    RankTest.Readout G e o U ∧ (∀ k, Mark P e k → Agree K (PrefixRedo K e U k)) ∧
    (∀ k, Mark P e k → PrefixRedo K e U k e e (G e e)) ∧
    ¬ Redo K e U e e (G e e) ∧ (∀ x y z, Redo K e U x y z → Origin P x ∧ Origin P y) := by
  intro K P
  have d := r.source.diagonal.tests
  have ax := (axis_run d).mpr run
  have read := (readout_iff G r).mpr ((MotionTest.trace_iff d).mpr ax)
  have no : ∀ s, ¬ Extends G e o s := fun _ ext => miss ((extends_iff G r).mp ext U read)
  have ns : ¬ RealAxis.Stationary P e := fun st =>
    no t ((RealAxis.stationary_iff_extends G r cp).mp st)
  have nf : ¬ RealAxis.FiniteCentres P e := fun fc =>
    ns ((RealAxis.finite_iff_stationary G r cp).mp fc)
  have fail : ¬ Marks.Matching P e f := fun m =>
    miss (((Marks.matching_iff d).mp m).1 U run)
  have only := (null_test r ax).mp miss
  exact ⟨fun s => nf s.2.2,nf,ns,no,fun c => fail (closed_matching G r c),
    fun ⟨_,_,_,_,v⟩ => fail (matching_of_realization r v),read,fun _ => finite_redo r ax,
    fun _ mk => (finite_redo r ax mk e e _).mp rfl,
    fun h => r.spine.unit (only _ _ _ h).1, only⟩

#print axioms meets_every
#print axioms escapes_every_list
#print axioms gap_of_miss
end Mesh
end Concise.FieldModel
