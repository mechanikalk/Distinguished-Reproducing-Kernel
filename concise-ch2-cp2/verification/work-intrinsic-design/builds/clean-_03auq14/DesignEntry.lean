import DesignBridge

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld
variable {F : Type} [Fld F]

open Concise.FieldModel
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open Concise.NativeIncidencePlane (Origin)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Seed Continuity RankTest OrbitTest SymmetryTest MotionTest ReflectionTest
open Fibres Readings ExtensionTest

/- The same concrete plane passes the homogeneous identity using only
   affine samples and fails persistence for a single readout. -/
def Gap : Prop :=
  let G := compactPoint (F:=Extension)
  let K := Entries G
  let P := Links K
  (∃ A : (Pt Extension → Extension) → Extension, Positive A ∧ AverageLaw G A ∧
    ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v) ∧
  LocalReturn G pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧ GermInvariant K pe po ∧
  (∃ x y, G x y ≠ G y x) ∧ (∃ i w, PlaneAt P pe pf po i w) ∧
  ¬ Flow.ClosedTable K ∧ ¬ ExtensionTest.Test G pe pf po ∧
  (¬ ∃ t, Copies G pe po t) ∧ (∀ t, ¬ Extends G pe po t) ∧
  ∃ U, RankTest.Readout G pe po U ∧
    (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k)) ∧
    (∀ x y z, Redo K pe U x y z → Origin P x ∧ Origin P y) ∧
    (∀ t c x y, ¬ PairAt K pe t U c x y) ∧ ¬ Agree K (Redo K pe U)

theorem positive_gap : Gap := by
  obtain ⟨whole,r,roots,_,germ,_,⟨U,tr,_,_,miss⟩,inv,_⟩ := MotionModels.obstruction
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fail⟩ := Concise.FieldModel.Escape.exact_boundary
  have read := (readout_iff _ r).mpr tr
  have run := (trace_iff r.source.diagonal.tests).mp tr
  let G := compactPoint (F:=Extension)
  have empty : ¬ ∃ z, Intersects (Links (Entries G)) pe U z := by
    intro hit
    obtain ⟨c,a,left⟩ := (simultaneous r run).mpr hit
    exact (miss c _ a r.spine.unit).1 left
  have nc : ¬ ∃ t, Copies G pe po t := by
    rintro ⟨t,h⟩
    exact inv ((rows_iff_invariant _ r).mp (pair_rows_all r h)).2.2
  obtain ⟨x,l,_⟩ := read.1
  obtain ⟨A,p,law,hom⟩ := of_loop x l
  have a := forced_asymmetry p law
  refine ⟨⟨A,p,law,hom⟩,(ReflectionTest.local_iff _).mpr r,whole,roots,germ,a.1,a.2,fail,
    ?_,nc,fun _ active => empty ((extends_iff _ r).mp active U read),
    U,read,fun _ => finite_redo r run,(null_test r run).mp empty,
    fun t c x y b => (miss c _ x r.spine.unit).1 b.1,?_⟩
  · rintro ⟨_,t,b,_⟩
    exact nc ⟨t,b⟩
  intro eq
  exact empty ((redo_active r run).mp (fun x y z => (eq x y z).mp))

theorem recorded_gap : VerifiedBit constructedTable Gap ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T Gap :=
  ⟨verify_proof _ positive_gap, record_in_solutions _ positive_gap⟩

#print axioms Gap
#print axioms positive_gap
#print axioms recorded_gap
end Concise.ClaudeModel.Design
