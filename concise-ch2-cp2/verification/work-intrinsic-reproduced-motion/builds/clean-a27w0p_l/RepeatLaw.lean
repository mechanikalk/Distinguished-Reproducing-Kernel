import RepeatCycle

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

namespace Repeat
open EdgeTest hiding Reports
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

open Common (Restrict)

/- One script can be written again, anywhere on the returned table.
   Its mark, values and witnesses need not have been used before. -/
def Law (K : X → X → X → Prop) (e f o : X) :=
  Reports K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
    ∃ j U, Script (Links (Common.Shared K e)) j U

theorem criterion (K : X → X → X → Prop) :
    Law K e f o ↔ ReturnsAt K e f o ∧ Reports K e o ∧ Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨h,t,g,_,_,⟨i,j,_,ij,_⟩,_⟩
    have r := local_geometry h g t
    exact ⟨r,h,(survives r h).mp ⟨i,j,ij⟩⟩
  rintro ⟨r,h,a⟩
  exact ⟨h,(local_of_swap r.rawSwap).2,r.2,_,(restart r h).mpr a⟩

theorem combined (K : X → X → X → Prop) :
    Law K e f o ↔ Reports K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
    (∀ D, Corresponds D (Common.Shared K e) (Common.Shared K e) ↔ Corresponds D K K) ∧ Agree (Common.Shared (Common.Shared K e) e) (Common.Shared (Common.Shared (Common.Shared K e) e) e) := by
  constructor
  · intro p
    obtain ⟨r,h,a⟩ := (Repeat.criterion K).mp p
    exact ⟨h,p.2.1,r.2,(joint_iff r h).mp a⟩
  rintro ⟨h,t,g,w⟩
  have r := local_geometry h g t
  exact (Repeat.criterion K).mpr ⟨r,h,(joint_iff r h).mpr w⟩

theorem returns (p : Law K e f o) (s : Script (Links K) e U) :
    Agree K (Redo K e U) := by
  obtain ⟨r,h,a⟩ := (Repeat.criterion K).mp p
  exact (Common.fixed_iff r (response r h s)).mpr ((fixed_hits r h).mp a U s)

theorem hits (p : Law K e f o) (s : Script (Links K) e U) :
    ∃ z, Intersects (Links K) e U z ∧ Radial (Links K) e z ∧
      ∀ y, Intersects (Links K) e U y → y=z := by
  obtain ⟨r,h,a⟩ := (Repeat.criterion K).mp p
  obtain ⟨z,hz⟩ := (fixed_hits r h).mp a U s
  exact ⟨z,hz,script_hit r h s hz⟩

theorem along (p : Law K e f o) (eq : Agree K L) : Law L e f o := by
  obtain ⟨r,h,a⟩ := (Repeat.criterion K).mp p
  obtain ⟨d,val⟩ := dual_tests_datum.mp r.datum
  have edge := eq.edges
  have s : ReturnsAt L e f o := datum_returns_at (dual_tests_datum.mpr
    ⟨move_tests d edge,fun x y z => (eq x y z).symm.trans
      ((val x y z).trans (edge.dual e true x y z))⟩)
  have same := links_agree eq
  have partners := r.source.same_partners s.source same
  refine (Repeat.criterion L).mpr ⟨s,?_,fun x y z =>
    (eq x y z).symm.trans ((a x y z).trans (shared_along eq e x y z))⟩
  intro x
  obtain ⟨v,D,t,xv,fixed,U,sc,⟨i,j,l,hj,q⟩,test⟩ := h x
  have tl : Transport L D := ⟨t.1,t.2.1,fun {i j k w} u v z =>
    (eq i j z).symm.trans ((t.2.2 u v z).trans (eq k w z))⟩
  have left (y) := (assignments_along eq e U o e y).1
  exact ⟨v,D,tl,xv,fun al => fixed ((aligned_change same e x).mpr al),
    U,script_along same sc,⟨i,j,(left i).mp l,(partners e j).mp hj,(same i j).mp q⟩,
    fun i j u v w => test i j ((left i).mpr u) ((partners e j).mpr v) ((same i j).mpr w)⟩

#print axioms Law
#print axioms criterion
#print axioms combined
#print axioms returns
#print axioms hits
#print axioms along

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
