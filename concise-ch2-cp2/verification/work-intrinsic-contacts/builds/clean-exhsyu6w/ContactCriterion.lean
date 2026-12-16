import ContactPlane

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A test at three marks. Both infinite tests are on the input
   incidence. No global permutation or coordinate field is supplied. -/
def Conditions (K : X → X → X → Prop) (e f o : X) :=
  let P := Links K
  OrbitSource K e f o ∧ HasReturn P K e f o ∧ (∀ u v, K e e u → K e e v → u=v) ∧
    UnitStreams P e ∧ Columns P e f (RowQuadrance P e f o)

/- Exactly the same tests characterize the entire marked solution
   on flags. Neither implication presupposes a motion on X. -/
theorem conditions_iff :
    Conditions K e f o ↔
      ∃ d : DualTests (Links K) e f o, let p := d.1.geometry.spine
        Agree K (Dual (Links K) e true) ∧
        ∃ i, Basis.Full (FlagPlane (Links K) e f) (east p) (north p) i := by
  let P := Links K
  have g : RowGraph P e f o (RowQuadrance P e f o) := .inl fun _ _ _ => Iff.rfl
  constructor
  · rintro ⟨s,ret,one,obs⟩
    have r := orbit_selection.mpr ⟨s,ret,one⟩
    exact ⟨s.diagonal.tests,exact_graph r (fun _ _ => Iff.rfl),
      (ContactsTest.plane_iff s.diagonal.tests g).mp obs⟩
  rintro ⟨d,eq,b⟩
  have a : Equivalent (Links K) (KernelEdges K) :=
    fun x y => ((tests_reconstruct d).both.1 x y).trans (eq.edges x y).symm
  have datum : Datum K e f o := dual_tests_datum.mpr
    ⟨move_tests d a,fun x y z => (eq x y z).trans (a.dual e true x y z)⟩
  obtain ⟨s,ret,one⟩ := orbit_selection.mp (datum_returns_at datum)
  exact ⟨s,ret,one,(ContactsTest.plane_iff d g).mpr b⟩

theorem conditions_function (F : X → X → X) :
    Conditions (Entries F) e f o ↔
      let P := Links (Entries F)
      OrbitSource (Entries F) e f o ∧ HasReturn P (Entries F) e f o ∧
        UnitStreams P e ∧ Columns P e f (RowQuadrance P e f o) :=
  ⟨fun ⟨s,v,_,obs⟩ => ⟨s,v,obs⟩,fun ⟨s,v,obs⟩ =>
    ⟨s,v,fun _ _ a b => Eq.trans (Eq.symm a) b,obs⟩⟩

theorem original_iff (K : X → X → X → Prop) :
    (∃ e f o, Conditions K e f o ∧ Readings.MovesFrame (Links K) e f) ↔
    Flow.ClosedTable K ∧ WholeComparison K := by
  apply Iff.trans _ closed_return_iff.symm
  constructor
  · rintro ⟨e,f,o,⟨s,v,one,obs⟩,m⟩
    have r := orbit_selection.mpr ⟨s,v,one⟩
    have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
      .inl fun _ _ _ => Iff.rfl
    obtain ⟨i,b⟩ := (columns_iff s.diagonal.tests g).mp ⟨m,obs⟩
    exact ⟨e,f,o,i,r,(repaired_full r).mp b⟩
  rintro ⟨e,f,o,i,r,v⟩
  obtain ⟨s,ret,one⟩ := orbit_selection.mp r
  have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  obtain ⟨m,obs⟩ := (columns_iff s.diagonal.tests g).mpr ⟨i,(repaired_full r).mpr v⟩
  exact ⟨e,f,o,⟨s,ret,one,obs⟩,m⟩

#print axioms Conditions
#print axioms conditions_iff
#print axioms conditions_function
#print axioms original_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
