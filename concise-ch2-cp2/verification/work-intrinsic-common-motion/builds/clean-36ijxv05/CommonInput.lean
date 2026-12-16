import CommonLocal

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- The comparisons retained simultaneously by every printed test. -/
def Shared (K : X → X → X → Prop) (e x a b : X) :=
  ∀ U, Script (Links K) e U → Redo K e U x a b

/- A permutation of the table fixes the second mark and moves
   a first input of one shared comparison. -/
def Moving (K : X → X → X → Prop) (e f : X) :=
  ∃ J : X → X, (∀ {x y}, J x = J y → x=y) ∧ (∀ y, ∃ x, J x=y) ∧
    J f=f ∧ (∀ x y z, K x y z ↔ K (J x) (J y) (J z)) ∧
    ∃ x a b, Shared K e x a b ∧ J x≠x

def DatumTest (K : X → X → X → Prop) (e f o : X) :=
  Reporting K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧ Moving K e f

theorem unpair (r : ReturnsAt K e f o) (h : Focus K e o) : Reporting K e o := by
  intro x
  obtain ⟨v,D,d,m,a,U,tr,q⟩ := h x
  have c := r.source.diagonal.tests
  obtain ⟨_,_,_,_,live⟩ := (axis_run c).mp ((MotionTest.trace_iff c).mp tr)
  exact ⟨v,D,(r.coupled_iff D).mp d,m,a,U,⟨⟨tr.1,tr.2.1⟩,paired_live live⟩,q⟩

theorem focus_from_twin (r : ReturnsAt K e f o) (h : Reporting K e o)
    (t : TwinRepresentative (Links K) e f) : ActionFrame.Focus K e o := by
  intro x
  obtain ⟨v,D,d,m,a,U,⟨⟨⟨i,j,s,edge,pr⟩,fast⟩,live⟩,q⟩ := h x
  have c := r.source.diagonal.tests
  have g := (generator_edge c).mpr ⟨j,s,edge⟩
  have run : PairedRun (Links K) e f U := ⟨i,g,pr,fast,paired_of_twin t live⟩
  exact ⟨v,D,(r.coupled_iff D).mpr d,m,a,U,
    (MotionTest.trace_iff c).mpr ((axis_run c).mpr run),q⟩

theorem reported_phase (r : ReturnsAt K e f o) (h : Reporting K e o) :
    ∃ i j, Generator (Links K) e i ∧ Adjoint (Links K) e f i j ∧ Links K i j := by
  obtain ⟨_,_,_,_,_,_,⟨⟨⟨i,j,s,ij,_⟩,_⟩,_⟩,_⟩ := h e
  have a := r.source.diagonal.tests
  exact ⟨i,j,(generator_edge a).mpr ⟨j,s,ij⟩,
    (conjugate_iff r.spine a.1.geometry.anchor).mp ((projective_star_iff r.spine).mp s),ij⟩

theorem graph_action {J : X → X} (onto : ∀ y, ∃ x, J x=y)
    (pres : ∀ x y z, K x y z ↔ K (J x) (J y) (J z)) :
    Corresponds (fun x y => J x=y) K K := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,onto⟩,?_⟩
  rintro x y z _ _ _ rfl rfl rfl
  exact pres x y z

#print axioms Shared
#print axioms Moving
#print axioms DatumTest
#print axioms unpair
#print axioms focus_from_twin
#print axioms reported_phase
#print axioms graph_action

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
