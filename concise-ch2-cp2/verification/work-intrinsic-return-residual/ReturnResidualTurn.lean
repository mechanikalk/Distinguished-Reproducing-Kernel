import ReturnResidualNatural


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

/-- A turn is tested only on common actions and on actions whose
    partner is the reverse. The surviving edge need not touch e. -/
def rs_turn (Q D : X → X → Prop) :=
  (∀ M, sc_pair Q M M → rs_edge Q M M D) ∧
  (∀ M, sc_pair Q M (Reverse M) → rs_edge Q M (Reverse M) D)

theorem rs_all (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : rs_paths Q e o) (d : Bridge Q Q D) (test : rs_turn Q D)
    (m : sc_pair Q M N) : rs_natural Q D M := by
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  obtain ⟨a,ea⟩ := m.1.1 e
  have ao : a≠o := fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ zero))
  obtain ⟨U,V,C,S,W,z,b,u,c,run,ez,bz,ba,_⟩ :=
    (h a (ct_aligned neq loc (m.1.aligned ea))).resolve_left ao
  have p := rs_positive sym u
  have t := sc_pair_run run c
  have q := sc_join p t
  have ex : Chain (Chain U (Reverse V)) (W C) e a := ⟨b,⟨z,ez,bz⟩,ba⟩
  intro x y u₁ v t₁
  exact rs_transfer d q (fun r s =>
    ct_faithful sym ne neq loc m q ea ex (fun _ => Iff.rfl) r s)
    (rs_compose d t (rs_observe sym zero ne loc rot d p (test.2 _ p))
      (rs_observe sym zero ne loc rot d t (test.1 _ t)))

theorem rs_probes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : rs_paths Q e o) (d : Bridge Q Q D) (test : rs_turn Q D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨t,at'⟩ := d.left a
  have row := rs_all sym zero ne loc rot h d test m yv ya at' vb
  have move : Q u t ↔ Q u b :=
    ⟨fun r => sym _ _ ((row u).mp (sym _ _ r)),fun r => sym _ _ ((row u).mpr (sym _ _ r))⟩
  exact (rb_hit sym m ya x).trans ((d.edge xu at').trans (move.trans (rb_hit sym m vb u).symm))

#print axioms rs_turn
#print axioms rs_all
#print axioms rs_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
