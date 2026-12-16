import ReflectMirror
import ReflectLift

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

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- All row labels are retained when testing equality of names. -/
theorem same_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x y : X) :
    (∀ z, F x z = F y z) ↔ SameRow (Links (Entries F)) x y := by
  have l := datum_links r.datum
  constructor
  · intro h z
    apply (l x z).trans
    apply Iff.trans _ (l y z).symm
    constructor
    · rintro ⟨v,w,s,t⟩
      exact ⟨v,w,(h z).symm.trans s,t⟩
    rintro ⟨v,w,s,t⟩
    exact ⟨v,w,(h z).trans s,t⟩
  intro h z
  exact (r.rows.2.2 (x:=x) (u:=y) (y:=z) (v:=z) h (fun _ => Iff.rfl) (F y z)).mpr rfl

theorem equality_on_rows (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x y : X) :
    (∀ z, F x z = F y z) ↔ ¬ x≠y :=
  (same_iff F r x y).trans
    ⟨r.source.diagonal.tests.1.geometry.spine.thin, nn_row r.source.diagonal.tests.1.geometry.spine⟩

theorem same_both (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (a : SameRow (Links (Entries F)) x u) (b : SameRow (Links (Entries F)) y v) :
    F x y = F u v :=
  (r.rows.2.2 a b (F u v)).mpr rfl

theorem axes_fixed (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (m : X → X) (h : ∀ x z, F (m x) z=F x z) :
    (∀ x, Radial (Links (Entries F)) e x → m x=x) ∧
    (∀ x y, m (F x y)=F x y) ∧
    (∀ x y, F x (m y)=F x y) ∧ ∀ x y, F (m x) (m y)=m (F x y) := by
  have p := r.source.diagonal.tests.1.geometry.spine
  have row (x) := (same_iff F r (m x) x).mp (h x)
  have axis (x) (rx : Radial (Links (Entries F)) e x) := p.frame.axis rx (row x)
  have all (x y) : m (F x y)=F x y := by
    have t := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
    exact axis _ (compact_adjoint p ((t x y _).mp rfl) ((t y x _).mp rfl)).radial
  exact ⟨axis,all,fun x y => same_both F r (fun _ => Iff.rfl) (row y),
    fun x y => (same_both F r (row x) (row y)).trans (all x y).symm⟩

#print axioms same_iff
#print axioms equality_on_rows
#print axioms same_both
#print axioms axes_fixed
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
