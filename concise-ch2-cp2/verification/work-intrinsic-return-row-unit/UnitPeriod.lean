import UnitCore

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}


/-- A two-step move from e to an axial contact determines its own
    intermediate mark. The companion moves the contact twice back
    to the original row. Commutation with the reversed companion
    then forces the period at the intermediate mark. -/
theorem un_period (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (t : sc_pair Q A B) (ia : A i a) (ai : Q a i) (ab : A a b) :
    SameRow Q b i := by
  have grid := w.2.2.2.2.2.2.2
  have q := sc_swap w.1 p
  obtain ⟨z,kz⟩ := q.1.1 k
  obtain ⟨u,zu⟩ := q.1.1 z
  have zi := (q.2.2 kz ei).mp ke
  have uk := (q.2.2 zu ik).mp zi
  have ek := w.1 _ _ ke
  have ri := p.1.aligned ei
  have rk := (p.1.2.2 ik e).mp ri
  have rz := (q.1.2.2 kz e).mp rk
  have ru := (q.1.2.2 zu e).mp rz
  have az := un_touch grid ((t.1.2.2 ia e).mp ri) rz ai zi
  have ue := un_touch grid ru (rw_align (.inl rfl)) uk ek
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨r,rv⟩ := q.1.2.1 v
  obtain ⟨s,zs⟩ := p.1.1 z
  obtain ⟨l,sl⟩ := q.1.1 s
  have rs := un_normal w p uv rv zu zs
  have vl := (ge_rows q rv sl).mp rs
  have vi := (ge_rows p uv ei).mp ue
  obtain ⟨x,xa⟩ := p.1.2.1 a
  obtain ⟨y,yz⟩ := p.1.2.1 z
  have same := (un_faithful w (sc_join p t) (sc_join p (sc_join p q))
    ⟨i,ei,ia⟩ ⟨i,ei,k,ik,kz⟩ az).1
  have bl := same x y b l ⟨a,xa,ab⟩ ⟨z,yz,s,zs,sl⟩ ((ge_rows p xa yz).mpr az)
  exact fun d => (bl d).trans ((vl d).symm.trans (vi d))

#print axioms un_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
