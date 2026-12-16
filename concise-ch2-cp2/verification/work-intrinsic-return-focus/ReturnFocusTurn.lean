import ReturnResidualSolution
import ReturnResidualModels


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

/-- Orient one point. For each target we may choose the paired
    motion and the edge afresh, after the orientation is known. -/
def fc_turns (Q : X → X → Prop) (e o : X) :=
  ∀ x, ∃ y T, Bridge Q Q T ∧ T x y ∧ Radial Q e y ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a ∧ rs_edge Q M N T

theorem fc_orient (t : fc_turns Q e o) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  intro x
  obtain ⟨y,T,d,xy,ry,_⟩ := t x
  exact ⟨y,T,d,xy,y,ry,fun _ => Iff.rfl⟩

theorem fc_cover (t : fc_turns Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a := by
  obtain ⟨_,_,_,_,_,q⟩ := t e
  intro a ra
  exact (q a ra).imp id fun ⟨M,N,m,ea,_⟩ => ⟨M,N,m,ea⟩

theorem fc_probes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (t : fc_turns Q e o) :
    ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  intro w
  obtain ⟨j,D,d,wj,rj,q⟩ := t w
  refine ⟨j,D,⟨d.left,d.right,?_⟩,wj,j,rj,fun _ => Iff.rfl⟩
  intro x y u v xu yv M N m
  obtain ⟨h,eh⟩ := m.1.1 e
  have ho : h≠o := fun eq => ne ((sc_origin m eh).mpr (eq.symm ▸ zero))
  obtain ⟨P,R,p,ph,c⟩ := (q h (ct_aligned neq loc (m.1.aligned eh))).resolve_left ho
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨z,az⟩ := d.left a
  have row := rs_transfer d p (fun r s =>
    ct_faithful sym ne neq loc m p eh ph (fun _ => Iff.rfl) r s)
    (rs_observe sym zero ne loc (fc_orient t) d p c) yv ya az vb
  have move : Q u z ↔ Q u b :=
    ⟨fun r => sym _ _ ((row u).mp (sym _ _ r)),fun r => sym _ _ ((row u).mpr (sym _ _ r))⟩
  exact (rb_hit sym m ya x).trans ((d.edge xu az).trans (move.trans (rb_hit sym m vb u).symm))

theorem fc_turns_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_turns Q e o := by
  obtain ⟨sym,neq,_,h,turns⟩ := ct_marked.mpr ⟨g,c⟩
  have loc := ct_first sym (sc_live sym g.2.2.1) neq h
  intro x
  obtain ⟨y,T,d,xy,al,w⟩ := turns x
  refine ⟨y,T,d,xy,ct_aligned neq loc al,?_⟩
  intro a ra
  exact (ct_partner loc ra).imp id fun ⟨M,N,m,ea⟩ => ⟨M,N,m,ea,rs_weaken w m⟩

#print axioms fc_turns
#print axioms fc_orient
#print axioms fc_cover
#print axioms fc_probes
#print axioms fc_turns_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
