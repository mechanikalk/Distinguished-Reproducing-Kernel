import ContactTransfer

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

/- A closure criterion that makes no global motion or rational
   separation assumption. The points here are incident flags. -/
theorem plane_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    let p := d.1.geometry.spine
    UnitStreams Q e ∧ Columns Q e f A ↔
      ∃ i, Basis.Full (FlagPlane Q e f) (east p) (north p) i := by
  intro p
  let P := FlagPlane Q e f
  let M := RowQuadrance P (east p) (north p) (center p)
  have gf : RowGraph P (east p) (north p) (center p) M := .inl fun _ _ _ => Iff.rfl
  have u := lift_unit_iff (flag_lift p) p (ae:=east p) rfl
  have c := lift_columns d g gf
  apply Iff.trans _ (unit_iff (flag_tests d) gf)
  exact ⟨fun ⟨a,b⟩ => ⟨flag_motion d M (c.mpr b),u.mpr a,c.mpr b⟩,
    fun ⟨_,a,b⟩ => ⟨u.mp a,c.mp b⟩⟩

theorem paired_full (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) :
    let p := d.1.geometry.spine
    let P := FlagPlane Q e f
    (∃ i, Generator P (east p) i) ∧
      ∀ i, Generator P (east p) i → Basis.Full P (east p) (north p) i := by
  intro p P
  obtain ⟨_,b⟩ := (ContactsTest.plane_iff d g).mp ⟨u,c⟩
  have gf : RowGraph P (east p) (north p) (center p)
      (RowQuadrance P (east p) (north p) (center p)) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨motion,recur,cov⟩ := full_readings (flag_tests d) gf b
  exact (readings_force (flag_tests d) gf motion recur cov).2.2.2.2.2

/- The exact extra requirement to return to the original representatives
   at these marks, once the paired-point structure has been recovered. -/
theorem same_points_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) :
    (∃ i, Basis.Full Q e f i) ↔ Readings.MovesFrame Q e f :=
  ⟨fun b => ((columns_iff d g).mpr b).1,fun m => (columns_iff d g).mp ⟨m,u,c⟩⟩

theorem same_points_twin (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) :
    Readings.MovesFrame Q e f ↔ TwinRepresentative Q e f := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have ct := contacts_of_columns c
  constructor
  · intro m
    exact still_twin h ab g (contacts_still d g m (unit_recurrent h ab g u) ct)
  intro twin
  obtain ⟨_,gi⟩ := contact_generator h ct
  obtain ⟨r,re,rf,m,_⟩ := twin_periodic h ab gi twin
  exact ⟨r,re,rf,m⟩

#print axioms plane_iff
#print axioms paired_full
#print axioms same_points_iff
#print axioms same_points_twin
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
