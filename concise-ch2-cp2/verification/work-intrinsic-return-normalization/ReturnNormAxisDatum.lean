import ReturnNormAxisLift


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

variable {A : (X → X → Prop) → (X → X → Prop) → Prop} {S : X → Prop}
variable {T P R : X → X → Prop}

theorem nr_axis_line (d : LineMotion Q D) (m : LineMotion Q M) :
    LineMotion Q (ir_push (Reverse D) M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := d.1 x
    obtain ⟨v,uv⟩ := m.1 u
    obtain ⟨y,yv⟩ := d.2.1 v
    exact ⟨y,u,v,xu,yv,uv⟩
  · intro y
    obtain ⟨v,yv⟩ := d.1 y
    obtain ⟨u,uv⟩ := m.2.1 v
    obtain ⟨x,xu⟩ := d.2.1 u
    exact ⟨x,u,v,xu,yv,uv⟩
  rintro x y ⟨u,v,xu,yv,uv⟩ k
  exact (d.2.2 xu k).trans ((m.2.2 uv k).trans (d.2.2 yv k).symm)

theorem nr_axis_pair (d : sc_pair Q D T) (m : sc_pair Q M N) :
    sc_pair Q (ir_push (Reverse D) M) (ir_push (Reverse T) N) := by
  refine ⟨nr_axis_line d.1 m.1,nr_axis_line d.2.1 m.2.1,?_⟩
  rintro _ _ _ _ ⟨_,_,xu,yv,uv⟩ ⟨_,_,as',bt,st⟩
  exact (d.2.2 xu as').trans ((m.2.2 uv st).trans (d.2.2 yv bt).symm)

theorem nr_axis_recover (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A) :
    ge_axis Q e o := by
  intro a ra
  rcases test a ra with eq|⟨M,N,S,_,m,cross,w⟩
  · exact .inl eq
  exact .inr ⟨M,N,S,m,nr_axis_all sym neq shift test m.1.1 m.1.2.1
    m.2.1.1 m.2.1.2.1 m.2.2 (nr_axis_pair m) cross,w⟩

theorem nr_axis_turn (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (d : Bridge Q Q D) (cross : nr_axis_cross Q A D D) : ge_cross Q e D D :=
  nr_axis_all sym neq shift test d.left d.right d.left d.right d.edge (ir_pair d.flip) cross

theorem nr_axis_of (h : ge_cross Q e D T) : nr_axis_cross Q (sc_pair Q) D T := by
  intro M N m
  exact ⟨e,h M N m⟩

theorem nr_axis_marked :
    ((∀ x y, Q x y → Q y x) ∧ ∃ A, e≠o ∧ ge_shift Q e o ∧ nr_axis_test Q e o A ∧
      ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ nr_axis_cross Q A D D) ↔
    ir_base Q e o ∧ sc_cycle Q e o := by
  refine Iff.trans ?_ ge_marked
  constructor
  · rintro ⟨sym,A,neq,sh,test,turn⟩
    refine ⟨sym,neq,sh,nr_axis_recover sym neq sh test,?_⟩
    intro x
    obtain ⟨y,D,d,xy,ey,cross⟩ := turn x
    exact ⟨y,D,d,xy,ey,nr_axis_turn sym neq sh test d cross⟩
  rintro ⟨sym,neq,sh,ax,turn⟩
  refine ⟨sym,sc_pair Q,neq,sh,?_,?_⟩
  · intro a ra
    rcases ax a ra with eq|⟨M,N,S,m,cross,w⟩
    · exact .inl eq
    exact .inr ⟨M,N,S,m,m,nr_axis_of cross,w⟩
  intro x
  obtain ⟨y,D,d,xy,ey,cross⟩ := turn x
  exact ⟨y,D,d,xy,ey,nr_axis_of cross⟩

theorem nr_axis_equiv : nr_axis_datum Q ↔ ir_datum Q := by
  constructor
  · rintro ⟨sym,e,o,h⟩
    exact ⟨e,o,nr_axis_marked.mp ⟨sym,h⟩⟩
  rintro ⟨e,o,g,c⟩
  exact ⟨g.1,e,o,(nr_axis_marked.mpr ⟨g,c⟩).2⟩

#print axioms nr_axis_line
#print axioms nr_axis_pair
#print axioms nr_axis_recover
#print axioms nr_axis_turn
#print axioms nr_axis_of
#print axioms nr_axis_marked
#print axioms nr_axis_equiv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
