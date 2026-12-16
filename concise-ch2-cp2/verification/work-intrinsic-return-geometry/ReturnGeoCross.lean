import ReturnGeoFaithful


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

theorem ge_same_direction (m : sc_pair Q M N) {P R : X → X → Prop}
    (p : sc_pair Q P R) (ey : M e y) (ez : P e z) : Aligned Q y z :=
  (p.1.2.2 ez y).mp (total_aligned_flip (m.1.aligned ey))

/-- Conjugation by an incidence bridge gives another paired motion.
    The crossed edge identifies their first images up to rows. -/
theorem ge_compare (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D)
    (m : sc_pair Q M N) (xa : M x a) (xb : ir_push (Reverse D) M x b) :
    SameRow Q a b := by
  obtain ⟨u,y,v,w,t,eu,ey,yv,uw,wt,vt⟩ := cross M N m
  obtain ⟨z,zt⟩ := d.right t
  have p := ir_pair d.flip m
  obtain ⟨k,ek⟩ := p.1.1 e
  have jk : ir_push (Reverse D) N u z := ⟨w,t,uw,zt,wt⟩
  have eq := ge_touch (ge_same_direction m p ey ek)
    ((d.edge yv zt).mpr vt) ((p.2.2 ek jk).mp eu)
  exact ge_faithful sym live neq loc m p ey ek eq xa xb

theorem ge_turn (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D) :
    sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨c,cb⟩ := d.right b
  have row := ge_compare sym live neq loc d cross m ya ⟨v,b,yv,cb,vb⟩
  have move : Q x a ↔ Q x c :=
    ⟨fun r => sym _ _ ((row x).mp (sym _ _ r)),fun r => sym _ _ ((row x).mpr (sym _ _ r))⟩
  exact (rb_hit sym m ya x).trans (move.trans ((d.edge xu cb).trans (rb_hit sym m vb u).symm))

theorem ge_diag (ea : Q e a) (r : rb_turn Q D) : ge_cross Q e D D := by
  intro M N m
  obtain ⟨u,eu⟩ := r.1 e
  obtain ⟨w,aw⟩ := r.1 a
  obtain ⟨y,v,ey,uv,yv⟩ := r.2.2.2 M N m e u eu
  obtain ⟨t,wt⟩ := m.2.1.1 w
  exact ⟨a,y,v,w,t,ea,ey,yv,aw,wt,(m.2.2 uv wt).mp ((r.2.2.1 eu aw).mp ea)⟩

theorem ge_cross_of (sym : ∀ x y, Q x y → Q y x)
    (hit : Q a e) (r : rb_turn Q D) : ge_cross Q e D D :=
  ge_diag (sym _ _ hit) r

#print axioms ge_same_direction
#print axioms ge_compare
#print axioms ge_turn
#print axioms ge_diag
#print axioms ge_cross_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
