import ReturnResidualFaithful


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

/-- A single incidence collision suffices for agreement of both orders
    everywhere, using the live input at that collision. -/
theorem rs_orders (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : rs_test Q) :
    ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z := by
  intro M D m d t a b ta tb
  obtain ⟨x,y,z,w,xy,xz,yw,zw⟩ := test M D m d
  have p := sc_join m d
  have q := sc_join d m
  obtain ⟨v,xv⟩ := q.1.1 x
  have row := ge_touch (ge_same_direction p q xz xv) zw ((q.2.2 xv yw).mp xy)
  exact rs_faithful sym zero ne loc rot p q (fun silent => silent _ xy) xz xv row ta tb

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

theorem rs_orders_map (d : Bridge Q R G)
    (orders : ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z) :
    ∀ M D, sc_pair R M M → sc_pair R D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow R y z := by
  rintro M D m g x y z ⟨a,xa,ay⟩ ⟨b,xb,bz⟩
  obtain ⟨u,ux⟩ := d.right x
  obtain ⟨v,vy⟩ := d.right y
  obtain ⟨w,wz⟩ := d.right z
  obtain ⟨i,ia⟩ := d.right a
  obtain ⟨j,jb⟩ := d.right b
  exact (ir_push_row d vy wz).mp (orders _ _ (ir_pair d.flip m) (ir_pair d.flip g)
    (x:=u) ⟨i,⟨x,a,ux,ia,xa⟩,a,y,ia,vy,ay⟩ ⟨j,⟨x,b,ux,jb,xb⟩,b,z,jb,wz,bz⟩)

#print axioms rs_orders
#print axioms rs_orders_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
