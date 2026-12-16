import ReturnContactPath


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

/-- One live quiet point supplies the direction outside the axis. -/
theorem ct_faithful {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ct_axis Q e o) (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z := by
  obtain ⟨f,nf,q⟩ := sx_live live loc.1
  exact ge_determined sym (fun _ => ct_partner loc)
    (fun _ => ct_aligned neq loc) (ge_off sym nf q) m p ea eb eq xy xz

theorem ct_compare (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ct_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D)
    (m : sc_pair Q M N) (xa : M x a) (xb : ir_push (Reverse D) M x b) :
    SameRow Q a b := by
  obtain ⟨u,y,v,w,t,eu,ey,yv,uw,wt,vt⟩ := cross M N m
  obtain ⟨z,zt⟩ := d.right t
  have p := ir_pair d.flip m
  obtain ⟨k,ek⟩ := p.1.1 e
  have jk : ir_push (Reverse D) N u z := ⟨w,t,uw,zt,wt⟩
  have eq := ge_touch (ge_same_direction m p ey ek)
    ((d.edge yv zt).mpr vt) ((p.2.2 ek jk).mp eu)
  exact ct_faithful sym live neq loc m p ey ek eq xa xb

theorem ct_turn (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ct_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D) :
    sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨c,cb⟩ := d.right b
  have row := ct_compare sym live neq loc d cross m ya ⟨v,b,yv,cb,vb⟩
  have move : Q x a ↔ Q x c :=
    ⟨fun r => sym _ _ ((row x).mp (sym _ _ r)),fun r => sym _ _ ((row x).mpr (sym _ _ r))⟩
  exact (rb_hit sym m ya x).trans (move.trans ((d.edge xu cb).trans (rb_hit sym m vb u).symm))

theorem ct_turns (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y := by
  intro x
  obtain ⟨y,D,d,xy,al,c⟩ := turn x
  obtain ⟨T,t,inc⟩ := rb_saturate sym (ct_turn sym live neq loc d c)
  exact ⟨y,T,t,inc _ _ xy,al⟩

#print axioms ct_faithful
#print axioms ct_compare
#print axioms ct_turn
#print axioms ct_turns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
