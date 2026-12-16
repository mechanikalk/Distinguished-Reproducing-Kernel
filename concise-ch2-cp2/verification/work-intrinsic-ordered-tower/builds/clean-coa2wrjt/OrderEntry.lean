import OrderLine
import OrderGap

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
namespace Euclid
open Mesh ClaudeModel.Design Flow

/- The two cubic tables share their marks. The compact table is the
   executable function on exactly the carrier used in both tests. -/
theorem dual_pair (F : Type) [Fld F] :
    Partners (Entries (compactPoint (F:=F))) (Dual Q pe false) pe pf po := by
  obtain ⟨p,a,c,k⟩ := datum_iff.mp (ReflectionExamples.model_frame F).1.datum
  have val := (partners_iff.mp (model_pair F)).2.2.2.2
  exact partners_iff.mpr ⟨p,a,c,k,fun x y z =>
    (val x y z).trans ((compact_graph F).edges.dual pe false x y z)⟩

def Separation : Prop :=
  let G := compactPoint (F:=Complex)
  let K := Entries G
  let P := Links K
  LocalReturn G pe pf po ∧ (∃ t, Copies G pe po t) ∧
  Partners K (Dual Q pe false) pe pf po ∧ WholeComparison K ∧
  IntrinsicChart K pe pf po ∧ PointLogic K ∧ CentreRoots K ∧ GermInvariant K pe po ∧
  (∀ x, Radial P pe x → ∃ U, PairedRun P pe pf U ∧ Intersects P pe U x) ∧
  (∃ A : (Pt Complex → Complex) → Complex, Positive A ∧ AverageLaw G A ∧
    ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v) ∧
  (∃ x y, G x y ≠ G y x) ∧ (∃ i w, PlaneAt P pe pf po i w) ∧
  (∀ x y z, LocalReturn G x y z → pe=x ∧ po=z) ∧
  (∀ z, CheckedColumn G pe po z) ∧
  (∀ D, Corresponds D K K ↔ D pe pe ∧ (Transport K D ∨ Crosses K D)) ∧
  (∀ b, ∃ D, Corresponds D K K ∧ OrderBit K D b) ∧
  ¬ RealAxis.FiniteTest G pe pf po ∧ ¬ RealAxis.FiniteCentres P pe ∧
  ¬ RealAxis.Stationary P pe ∧ (∀ t, ¬ Extends G pe po t) ∧
  ¬ ClosedTable K ∧ (¬ ∃ R a b c, RealizesKernel R a b c K) ∧
  (∃ U, RankTest.Readout G pe po U ∧ (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k)) ∧
    (∀ k, Mark P pe k → PrefixRedo K pe U k pe pe (G pe pe)) ∧
    ¬ Redo K pe U pe pe (G pe pe) ∧ (∀ x y z, Redo K pe U x y z → Origin P x ∧ Origin P y)) ∧
  ∃ U, Printed P pe pe U ∧ FastGraph P pe U ∧ RealAxis.Compatible P pe U ∧
    (∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z ∧ U j z) ∧
    ∀ z, ∃ N : Nat, ∀ m : Nat, N ≤ m →
      ¬ RealAxis.Through P pe U (Cplx.ofReal (num m),𝟘) z

theorem copies_without_centres : Separation := by
  let G := compactPoint (F:=Complex)
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame Complex
  obtain ⟨l,w,c,g,⟨t,cp⟩,hit,law,asym,plane⟩ := copying_plane stable signTest total bounded
  obtain ⟨marks,cols,_,_,_,_,orders,_,both,_⟩ :=
    SymmetryTest.from_rows G l (pair_rows_all r cp)
  obtain ⟨U,run,miss⟩ := missing stable signTest enumerator eq
  obtain ⟨bad,nf,ns,ne,nc,nr,finite⟩ := gap_of_miss G r cp run miss
  exact ⟨l,⟨t,cp⟩,dual_pair Complex,w,r.source.intrinsic_chart,r.source.point_logic,c,g,hit,law,
    asym,plane,marks,cols,orders,both,bad,nf,ns,ne,nc,nr,⟨U,finite⟩,
    printed_cut stable signTest enumerator eq⟩

theorem recorded_separation :
    VerifiedBit (Entries (compactPoint (F:=Complex))) Separation ∧
    VerifiedBit constructedTable Separation ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T Separation :=
  ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr copies_without_centres,
    verify_proof _ copies_without_centres,record_in_solutions _ copies_without_centres⟩

#print axioms dual_pair
#print axioms Separation
#print axioms copies_without_centres
#print axioms recorded_separation
end Euclid
end Concise.FieldModel
