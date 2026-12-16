import ReturnBasisDiagonal
import ReturnBasisNull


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

/-- Two reference names satisfy local tests and self-incident points
    do not cover all radial sets. No isolated or moving point is named. -/
def rb_datum (Q : X → X → Prop) :=
  (¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ∧ ∃ e o, rb_constraints Q e o

/-- A witnessed change at an axial edge is recovered even though the
    input merely rules out stationarity of the entire graph. -/
theorem rb_witness (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e := by
  have ne := sc_live g.1 g.2.2.1
  have law := rb_local_of g c
  have ax := rb_orbit g.1 g.2.1 ne law
  have s := sx_graph g.1 g.2.1 ne
  have step := sc_step g.1 g.2.1 g.2.2.1 (sc_position s g.2.2.2.1) ax
  obtain ⟨t,rt,et⟩ := rb_reference g.1 g.2.1 ne step (rb_return g.2.1 ne law)
  obtain ⟨_,_,m,mt⟩ := (rb_shift_partner ne law rt).resolve_left
    (fun eq => g.2.1 _ (eq ▸ g.1 _ _ et))
  exact ⟨_,_,t,m,mt,g.1 _ _ et,rb_clean g c e⟩

theorem rb_moves (g : ir_base Q e o) (c : sc_cycle Q e o) : ¬ ∀ x, rb_still Q x := by
  obtain ⟨_,_,_,m,et,te,no⟩ := rb_witness g c
  exact fun all => no ((all e _ _ m _ et e).mpr te)

theorem rb_marked :
    (¬ ∀ x, rb_still Q x) ∧ rb_constraints Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o :=
  ⟨fun h => rb_previous h.2 h.1,fun h => ⟨rb_moves h.1 h.2,rb_conditions h.1 h.2⟩⟩

/-- Noncoverage, a witnessed line, moving rows and a missing loop at
    the reference are interchangeable under the simultaneous tests. -/
theorem rb_gap (h : rb_constraints Q e o) :
    ((¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ↔ ¬ ∀ x, rb_still Q x) ∧
    ((¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ↔ ∃ x, ∀ y, Radial Q x y → ¬ Q y y) := by
  have fwd : (¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) → ¬ ∀ x, rb_still Q x := by
    intro gap
    obtain ⟨g,c⟩ := rb_at_origin h (rb_zero_of_gap h gap)
    exact rb_moves g c
  have all : (¬ ∀ x, rb_still Q x) → ∃ x, ∀ y, Radial Q x y → ¬ Q y y :=
    fun m => ⟨e,fun y _ => rb_no_loop h m y⟩
  have rev : (∃ x, ∀ y, Radial Q x y → ¬ Q y y) → ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y := by
    rintro ⟨x,no⟩ cover
    obtain ⟨y,ry,loop⟩ := cover x
    exact no y ry loop
  exact ⟨⟨fwd,fun m => rev (all m)⟩,⟨fun gap => all (fwd gap),rev⟩⟩

theorem rb_motion : rb_datum Q ↔ (¬ ∀ x, rb_still Q x) ∧ ∃ e o, rb_constraints Q e o := by
  constructor
  · rintro ⟨gap,e,o,h⟩
    exact ⟨(rb_gap h).1.mp gap,e,o,h⟩
  rintro ⟨moves,e,o,h⟩
  exact ⟨(rb_gap h).1.mpr moves,e,o,h⟩

theorem rb_equiv : rb_datum Q ↔ ir_datum Q := by
  apply rb_motion.trans
  constructor
  · rintro ⟨moves,e,o,h⟩
    exact ⟨e,o,rb_previous h moves⟩
  rintro ⟨e,o,g,c⟩
  exact ⟨rb_moves g c,e,o,rb_conditions g c⟩

theorem rb_tests (h : rb_constraints Q e o) :
    ((¬ ∀ x, rb_still Q x) ↔ ¬ Q e e) ∧
    ((¬ ∀ x, rb_still Q x) ↔ Origin Q o) ∧
    ((¬ ∀ x, rb_still Q x) ↔ ∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e) := by
  have back : Origin Q o → ¬ ∀ x, rb_still Q x := fun z =>
    rb_moves (rb_at_origin h z).1 (rb_at_origin h z).2
  refine ⟨⟨fun m => rb_no_loop h m e,fun no =>
    back (rb_origin h.1 no h.2.1 h.2.2.1 (rb_selected h))⟩,⟨rb_zero h,back⟩,?_,?_⟩
  · intro m
    obtain ⟨g,c⟩ := rb_previous h m
    exact rb_witness g c
  rintro ⟨_,_,_,p,et,te,no⟩ all
  exact no ((all e _ _ p _ et e).mpr te)

/-- The local conditions alone can hold on a full relation. -/
theorem rb_degenerate :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X), rb_constraints Q e o ∧
      e=o ∧ (∀ x, rb_still Q x) ∧ (∀ z, ¬ Origin Q z) ∧ ¬ rb_datum Q := by
  obtain ⟨X,Q,e,o,sym,sh,loc,turn,_,eq,full,bad,fail⟩ := rb_null_address
  have cond : rb_constraints Q e o := by
    refine ⟨sym,sh,loc,?_⟩
    intro x
    obtain ⟨y,D,d,xy,al,u,a,ue,ra,same⟩ := turn x
    obtain ⟨T,t,inc⟩ := rb_saturate sym d
    exact ⟨y,T,t,inc _ _ xy,al,u,a,inc _ _ ue,ra,same⟩
  exact ⟨X,Q,e,o,cond,eq,fun _ _ _ _ _ _ _ => ⟨fun _ => full _ _,fun _ => full _ _⟩,bad,fun h => fail (rb_equiv.mp h)⟩

#print axioms rb_datum
#print axioms rb_witness
#print axioms rb_moves
#print axioms rb_marked
#print axioms rb_gap
#print axioms rb_motion
#print axioms rb_equiv
#print axioms rb_tests
#print axioms rb_degenerate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
