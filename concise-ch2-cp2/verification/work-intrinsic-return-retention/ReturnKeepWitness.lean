import ReturnKeepSecond
import ReturnKeepEvery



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


variable {L A B : X → X → X → Prop}


/-- A single inhabited cell of the first reply suffices when its
    answers all share one old contact. The cell is unrestricted. -/
theorem kp_witness (h : kp_answer Q e o L)
    (cell : L i j y) (contact : ∀ z, L i j z → Q x z) : dg_base Q e o := by
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨a,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have recg : Recognized L (Links (kp_seed Q a c)) :=
    ⟨x,y,(v x y).mp (contact y cell),⟨i,j,cell⟩,fun z same =>
      (v x z).mp (contact z ((same i j).mp cell))⟩
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests (g.tests_iff.mp recg) v.reverse)⟩

theorem kp_witness_iff : dg_base Q e o ↔
    ∃ L, kp_answer Q e o L ∧ ∃ i j x y, L i j y ∧ ∀ z, L i j z → Q x z := by
  refine ⟨?_,fun ⟨_,h,_,_,_,_,cell,contact⟩ => kp_witness h cell contact⟩
  intro base
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨L,h,_,v⟩ := kp_accepted st
  obtain ⟨_,x,_,_,_,edge⟩ := (dual_tests_start.mpr st).1.geometry.anchor
  have row : L o o e := h.2.1 _ _ _ (.inr ⟨rfl,rfl⟩)
  refine ⟨L,h,o,o,x,e,row,?_⟩
  intro z l
  exact datum_functional (sx_table st).1 _ _ _ _ ((v _ _ _).mp row) ((v _ _ _).mp l) ▸ edge

/-- A further reply need only maintain a single contact for the
    alternative answers at a single cell. -/
theorem kp_local (h : kp_answer Q e o L) (s : FullReply L A)
    (cell : L i j y) (touch : Links A x y)
    (back : ∀ z, L i j z → Links A x z → Q x z) : dg_base Q e o := by
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨a,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  obtain ⟨b,k,t,_,_,rfl⟩ := s
  have d := Transport.links (kp_variation L b k t)
  have used : LabelUse L y := ⟨i,j,cell⟩
  have recg : Recognized L (Links (kp_seed Q a c)) := by
    refine ⟨x,y,(v _ _).mp (back _ cell touch),used,?_⟩
    intro z role
    have move : Variation L b k y z := .inl (.inr ⟨used,role⟩)
    exact (v _ _).mp (back _ ((role i j).mp cell)
      ((d.edge (variation_self L b k x) move).mp touch))
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests (g.tests_iff.mp recg) v.reverse)⟩

#print axioms kp_witness
#print axioms kp_witness_iff
#print axioms kp_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
