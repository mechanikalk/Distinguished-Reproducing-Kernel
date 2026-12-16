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

/- Pull both original tables back along the point projection. The same
   projection works for each sign and recovers the same flag incidence. -/
theorem flag_signed_geometry (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) (sign : Bool) :
    let K := Polar.Table (Dual Q e sign) (Flag.point (Q:=Q) (e:=e) (f:=f))
    Flow.ClosedTable K ∧ Equivalent (FlagPlane Q e f) (TableEdges K) ∧
      (Pole K ↔ sign=false) ∧ (WholeComparison K ↔ sign=true) := by
  intro K
  have p := d.1.geometry.spine
  obtain ⟨_,a⟩ := (ContactsTest.plane_iff d g).mp ⟨u,c⟩
  have h := a.intrinsic.inputs
  have agree : Agree K (Dual (FlagPlane Q e f) (east p) sign) :=
    fun x y z => (dual_on_flags p d.1.geometry.anchor sign x y z).symm
  have closed := Flow.close_of_dual (Basis.full_iff.mp a) sign agree
  have pole := (complete_of_dual h sign agree).2
  refine ⟨closed,fun x y => ((panel_of_three h).table_edges sign x y).trans
    (agree.table x y).symm,pole,(closed_whole_iff closed).trans ?_⟩
  cases sign
  · exact ⟨fun clear => (clear (pole.mpr rfl)).elim,fun eq => Bool.noConfusion eq⟩
  exact ⟨fun _ => rfl,fun _ q => Bool.noConfusion (pole.mp q)⟩

theorem flag_signs (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) :
    ∀ sign, let K := Polar.Table (Dual Q e sign) (Flag.point (Q:=Q) (e:=e) (f:=f))
      Flow.ClosedTable K ∧ (WholeComparison K ↔ sign=true) := by
  intro sign
  have v := flag_signed_geometry d g u c sign
  exact ⟨v.1,v.2.2.2⟩

/- The transpose acts on the two input flags and leaves the output
   point untouched, even before any recurrence assumption. -/
theorem paired_transpose (d : DualTests Q e f o) (sign : Bool) (x y : Flag Q e f) (z : X) :
    Dual Q e sign x.point y.point z ↔ Dual Q e sign y.partner x.partner z :=
  twin_dual_flip d.1.geometry.spine (dilation_order d.1.geometry.spine d.1.geometry.anchor d.2)
    x.matchPoint y.matchPoint sign z

theorem flag_transpose (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    (∀ x : Flag Q e f, (x.turn p).turn p = x) ∧
    ∀ sign, let K := Polar.Table (Dual Q e sign) (Flag.point (Q:=Q) (e:=e) (f:=f))
      ∀ x y z, K x y z ↔ K (y.turn p) (x.turn p) z := by
  intro p
  exact ⟨fun _ => rfl,fun sign x y z => paired_transpose d sign x y z.point⟩

theorem flag_dual_transpose (d : DualTests Q e f o) (sign : Bool) (x y z : Flag Q e f) :
    let p := d.1.geometry.spine
    let K := Dual (FlagPlane Q e f) (east p) sign
    K x y z ↔ K (y.turn p) (x.turn p) z := by
  intro p K
  have graph := dual_on_flags p d.1.geometry.anchor sign
  exact (graph x y z).trans ((paired_transpose d sign x y z.point).trans
    (graph (y.turn p) (x.turn p) z).symm)

#print axioms flag_signed_geometry
#print axioms flag_signs
#print axioms paired_transpose
#print axioms flag_transpose
#print axioms flag_dual_transpose
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
