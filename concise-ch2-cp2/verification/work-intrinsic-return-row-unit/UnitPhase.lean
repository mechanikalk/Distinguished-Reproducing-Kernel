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

theorem un_other (w : un_marked Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := un_central w s ez zr ei ik
  have c := (un_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)
/-- A single enlargement by equal output rows serves every cyclic
    path and every new mark on the same orbit. -/
theorem un_paths (w : un_marked Q e o f M D P) (p : sc_pair Q H J) (ei : H e i) :
    ∃ U, (∃ T a b, pmv_pair Q U T ∧ U i a ∧ T b i ∧ ¬ SameRow Q a b) ∧
      ∀ A B a, sc_pair Q A B → A i a → op_path U A B i a := by
  obtain ⟨T,x,y,m,ex,ye,ne⟩ := w.2.2.2.2.2.2.2.1
  have t := un_exact w m
  obtain ⟨U,q,inc⟩ := ge_saturate t
  obtain ⟨a,ia⟩ := t.1.1 i
  obtain ⟨b,bi⟩ := t.2.1.2.1 i
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,yd⟩ := p.1.1 y
  have ac := un_central w p ei ia ex xc
  have bd := un_other w t p ei bi ye yd
  refine ⟨U,⟨T,a,b,pmv_of q,inc _ _ _ ia am_refl,bi,fun row =>
    ne ((ge_rows p xc yd).mpr (am_trans (am_rev ac) (am_trans row bd)))⟩,?_⟩
  intro A B a s ia
  obtain ⟨l,li⟩ := s.2.1.2.1 i
  obtain ⟨r,lr⟩ := t.1.1 l
  obtain ⟨v,rv⟩ := s.1.1 r
  obtain ⟨k,ka⟩ := s.2.1.2.1 a
  obtain ⟨z,kz⟩ := t.1.1 k
  exact ⟨l,r,k,v,li,inc _ _ _ lr am_refl,rv,ka,inc _ _ _ kz (un_cross w s ia ka kz li lr rv)⟩

#print axioms un_other
#print axioms un_paths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
