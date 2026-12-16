import ReturnParallelLabDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- One positive reading survives the movement of both labels by D. -/
def ent_survives (Q D H : X → X → Prop) :=
  ∃ x y u v, D x u ∧ D y v ∧ Chain H Q x y ∧ Chain H Q u v

theorem ent_aligned (d : Bridge Q Q D) (p : sc_pair Q H J)
    (xu : D x u) (xa : H x a) (ar : D a i) (ub : H u b) : Aligned Q i b :=
  (p.1.2.2 ub i).mp (total_aligned_flip ((ir_aligned d xu ar).mp (p.1.aligned xa)))

theorem ent_overlap (d : Bridge Q Q D) (p : sc_pair Q H J) :
    ent_survives Q D H ↔ co_overlap Q D H := by
  constructor
  · rintro ⟨x,y,u,v,xu,yv,⟨a,xa,ay⟩,b,ub,bv⟩
    obtain ⟨i,ai⟩ := d.left a
    obtain ⟨l,ly⟩ := p.2.1.2.1 y
    obtain ⟨w,lw⟩ := d.left l
    obtain ⟨j,wj⟩ := p.2.1.1 w
    have row := ge_touch (ent_aligned d p xu xa ai ub) ((d.edge ai yv).mp ay) bv
    have xl := (p.2.2 xa ly).mpr ay
    exact co_expand d p ⟨x,l,i,j,xl,⟨a,xa,ai⟩,⟨w,lw,wj⟩,
      (row j).mpr ((p.2.2 ub wj).mp ((d.edge xu lw).mp xl))⟩
  intro s
  obtain ⟨x,l,i,j,xl,⟨a,xa,ai⟩,⟨w,lw,wj⟩,ij⟩ := co_cancel d p s
  obtain ⟨y,ly⟩ := p.2.1.1 l
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  obtain ⟨b,ub⟩ := p.1.1 u
  have ay := (p.2.2 xa ly).mp xl
  have row := ge_touch (ent_aligned d p xu xa ai ub) ij ((p.2.2 ub wj).mp ((d.edge xu lw).mp xl))
  exact ⟨x,y,u,v,xu,yv,⟨a,xa,ay⟩,b,ub,(row v).mp ((d.edge ai yv).mp ay)⟩

theorem ent_row (p : sc_pair Q H J) (xa : H x a) :
    Chain H Q x y ↔ Q a y :=
  ⟨fun ⟨_,xz,zy⟩ => (sc_row p xz xa y).mp zy,fun ay => ⟨a,xa,ay⟩⟩

theorem ent_exact (d : sc_pair Q D V) (p : sc_pair Q H J)
    (xa : H x a) (ai : D a i) (ub : H u b) :
    (∀ y v, V y v → (Chain H Q x y ↔ Chain H Q u v)) ↔ SameRow Q i b := by
  constructor
  · intro s v
    obtain ⟨y,yv⟩ := d.2.1.2.1 v
    exact (d.2.2 ai yv).symm.trans ((ent_row p xa).symm.trans ((s y v yv).trans (ent_row p ub)))
  intro row y v yv
  exact (ent_row p xa).trans ((d.2.2 ai yv).trans ((row v).trans (ent_row p ub).symm))

#print axioms ent_survives
#print axioms ent_aligned
#print axioms ent_overlap
#print axioms ent_row
#print axioms ent_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
