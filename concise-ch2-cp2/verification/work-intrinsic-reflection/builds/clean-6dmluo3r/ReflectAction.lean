import ReflectFaces
import ReflectTwice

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


variable {g : X → X}

theorem signed_labels (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (s : Bool) (u v w : Flag Q e f) :
    Dual (FlagPlane Q e f) (east p) s (reflect p t u) (reflect p t v) w ↔
      Dual (FlagPlane Q e f) (east p) s u v w :=
  row_dual (flag_spine p) (fun a => reflected_row p t u a.point)
    (fun a => reflected_row p t v a.point) s w

theorem axial_fixed (p : Spine Q e f o) (t : ∀ x, Twin Q e f x (g x))
    (u : Flag Q e f) (rx : Radial Q e u.point) : reflect p t u=u :=
  (flag_lift p).single rx (p.frame.axis rx (reflected_row p t u)).symm |>.symm

/- The symmetry fixes every label, even with only one input changed. -/
theorem exact_action (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : ∀ x, Twin (Links (Entries F)) e f x (g x)) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    let a := reflect p t
    (∀ u v, G (a u) v=G u v) ∧ (∀ u v, G u (a v)=G u v) ∧
    (∀ u v, a (G u v)=G u v) ∧ ∀ u v, G (a u) (a v)=a (G u v) := by
  intro p G a
  have left (u v) : G (a u) v=G u v :=
    (flag_entries F r (a u) v (G u v)).mp ((same_iff F r _ _).mpr (reflected_row p t u) v.point)
  have facts := axes_fixed G (lift_return F r) a left
  exact ⟨left,facts.2.2.1,facts.2.1,facts.2.2.2⟩

/- Rigidity only quantifies over self-inverse transformations. -/
def Rigid (F : X → X → X) :=
  ∀ m : X → X, (∀ x, m (m x)=x) → (∀ x z, F (m x) z=F x z) → ∀ x, m x=x

theorem stable_rigid (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : StableEquality X) : Rigid F :=
  fun _ _ a x => s _ _ ((equality_on_rows F r _ _).mp (a x))

theorem rigid_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : ∀ x, Twin (Links (Entries F)) e f x (g x)) (inv : ∀ x, g (g x)=x) :
    Rigid (flag_function F r) ↔ StableEquality X := by
  have p := r.source.diagonal.tests.1.geometry.spine
  exact ⟨fun h => (fixes_all_iff p t inv).mp (h _ (reflect_twice p t inv)
    (exact_action F r t).1),fun s => stable_rigid _ (lift_return F r) ((stable_flag p).mpr s)⟩

#print axioms signed_labels
#print axioms axial_fixed
#print axioms exact_action
#print axioms Rigid
#print axioms stable_rigid
#print axioms rigid_iff
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
