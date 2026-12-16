import ReturnScalarLift
import ReturnScalarMaps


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

variable {x' y' : Y}

theorem cx_embed (p : Spine Q e f o) (ri : Radial Q e i) (a : Adjoint Q e f x x) :
    Cartesian Q e f i x x o :=
  ⟨a,adjoint_zero p,o,p.times_zero_right ri,
    (Seed.moves p.incidence p.moves).plus_zero a.1 p.origin⟩

theorem cx_includes (p : Spine Q e f o) (q : Spine R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (h : T x x') :
    cx_lift Q e f i R E F I T x x' :=
  ⟨x,o,x',O,cx_embed p (cx_live p ph).1 (m.1 h).1,
    cx_embed q (cx_live q pk).1 (m.1 h).2,h,(cx_fixed_unit p q m).2⟩

theorem cx_star_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T y y')
    (k : Adjoint Q e f x y) : Adjoint R E F x' y' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨a,_,c,_,g,g',ac,_⟩ := id hx
  obtain ⟨z,aa,xy⟩ := (cx_trace p (cx_ab s) ph g).mp k
  obtain ⟨w,zw⟩ := m.2.1 z (g.realPart.add p g.realPart aa aa)
  exact (cx_trace q (cx_ab t) pk g').mpr
    ⟨w,(m.2.2.2.1 ac ac zw).mp aa,(cx_sum_lift s t ph pk m hx hy (cx_includes p q ph pk m zw)).mp xy⟩

theorem cx_extend (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    cx_field Q e f R E F (cx_lift Q e f i R E F I T) := by
  refine ⟨⟨?_,fun _ r => cx_build s t ph pk m r,?_,cx_sum_lift s t ph pk m,
    cx_prod_lift s t ph pk m⟩,?_⟩
  · rintro _ _ ⟨_,_,_,_,g,h,_⟩
    exact ⟨g.radial,h.radial⟩
  · intro y ry
    obtain ⟨x,_,_,_,_,a,b,c,d⟩ := cx_build t s pk ph (cx_reverse m) ry
    exact ⟨x,_,_,_,_,b,a,c,d⟩
  exact fun x y => ⟨cx_star_lift s t ph pk m x y,
    cx_star_lift t s pk ph (cx_reverse m) (cx_reflect x) (cx_reflect y)⟩

theorem cx_axis_i (p : Spine Q e f o) (ri : Radial Q e i) :
    Cartesian Q e f i i o e := by
  have ops := Seed.moves p.incidence p.moves
  exact ⟨adjoint_zero p,adjoint_unit p,i,p.unit_right ri,
    ops.commute p.origin (ops.plus_zero ri p.origin)⟩

theorem cx_image_i (p : Spine Q e f o) (q : Spine R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    cx_lift Q e f i R E F I T i I :=
  ⟨o,e,O,E,cx_axis_i p (cx_live p ph).1,cx_axis_i q (cx_live q pk).1,
    (cx_fixed_unit p q m).2,(cx_fixed_unit p q m).1⟩

#print axioms cx_embed
#print axioms cx_includes
#print axioms cx_star_lift
#print axioms cx_extend
#print axioms cx_axis_i
#print axioms cx_image_i
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
