import FibreFrame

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Recover the test on the table's own incidence, keeping the given
   marks and the same generator throughout the change of incidence. -/
theorem frame_from_read (p : Spine Q e f o) (g : RealizesKernel Q e f i K)
    (read : ∀ y, Probes.Reads K y) :
    FrameTest K e f o ∧ TwinRepresentative (Links K) e f ∧ Basis.Full (Links K) e f i := by
  have r : ReturnsAt K e f o := (Profile.realized_iff g).mpr ⟨p.origin,p.sweep⟩
  have t := transfer_three g.1 (realizes_links g)
  have b := (read_full (comparison_one.mpr ⟨_,_,_,r⟩)
    ((realization_iff_three r).mpr t) read).1
  have d := r.source.diagonal.tests
  have a : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  obtain ⟨_,obs⟩ := (columns_iff d a).mpr ⟨i,b⟩
  obtain ⟨j,v⟩ := (ContactsTest.plane_iff d a).mp obs
  exact ⟨frame_returns.mpr ⟨r,(meets_iff d).mpr ⟨j,v.intrinsic.inputs⟩⟩,
    ((repaired_full r).mp b).1,b⟩

theorem repeat_read (w : FrameTest K e f o) (read : ∀ y, Probes.Reads K y) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))
    FrameTest T (east p) (north p) (center p) ∧ TwinRepresentative (Links T) (east p) (north p) ∧
      ∃ i, Basis.Full (Links T) (east p) (north p) i := by
  intro p T
  obtain ⟨_,_,j,g⟩ := paired_realization w
  obtain ⟨next,twin,b⟩ := frame_from_read (flag_spine p) g (flag_reads_all (frame_returns.mp w).1 read)
  exact ⟨next,twin,j,b⟩

theorem repeat_three (F : X → X → X) (w : FrameTest (Entries F) e f o)
    {j : Flag (Links (Entries F)) e f}
    (t : Three (FlagPlane (Links (Entries F)) e f) (east w.1.diagonal.tests.1.geometry.spine)
      (north w.1.diagonal.tests.1.geometry.spine) j) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Entries (flag_function F (frame_returns.mp w).1)
    FrameTest T (east p) (north p) (center p) ∧ TwinRepresentative (Links T) (east p) (north p) ∧
      Basis.Full (Links T) (east p) (north p) j := by
  intro p T
  obtain ⟨_,_,_,g⟩ := paired_realization w
  have eq := flag_entries F (frame_returns.mp w).1
  exact frame_from_read (flag_spine p)
    ⟨t,fun x y z => (eq x y z).symm.trans (g.2 x y z)⟩ (entries_read _)

theorem repeat_at (F : X → X → X) (w : FrameTest (Entries F) e f o)
    {j : Flag (Links (Entries F)) e f}
    (b : Basis.Full (FlagPlane (Links (Entries F)) e f) (east w.1.diagonal.tests.1.geometry.spine)
      (north w.1.diagonal.tests.1.geometry.spine) j) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Entries (flag_function F (frame_returns.mp w).1)
    FrameTest T (east p) (north p) (center p) ∧ TwinRepresentative (Links T) (east p) (north p) ∧
      Basis.Full (Links T) (east p) (north p) j :=
  repeat_three F w b.intrinsic.inputs

/- No input orientation is required to repeat the construction. -/
theorem repeat_frame (F : X → X → X) (w : FrameTest (Entries F) e f o) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Entries (flag_function F (frame_returns.mp w).1)
    FrameTest T (east p) (north p) (center p) ∧ TwinRepresentative (Links T) (east p) (north p) ∧
      ∃ i, Basis.Full (Links T) (east p) (north p) i := by
  obtain ⟨_,_,j,g⟩ := paired_realization w
  obtain ⟨next,twin,b⟩ := repeat_three F w g.1
  exact ⟨next,twin,j,b⟩

#print axioms frame_from_read
#print axioms repeat_read
#print axioms repeat_three
#print axioms repeat_at
#print axioms repeat_frame
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
