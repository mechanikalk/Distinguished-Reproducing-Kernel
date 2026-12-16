import UnitLiteral
import UnitOrigin
import UnitGrid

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

open Concise.ContactInput

/-- Repeated names of the blank row may differ. Enlarge the partner
    within equal rows so that the shift has the specified literal endpoint. -/
theorem un_move_shift (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (fj : H f j) :
    ∃ N, pmx_map Q N ∧ N o i ∧ rw_step Q i j N := by
  have q := sc_swap w.1 p
  obtain ⟨T,r,s⟩ := ge_saturate q
  obtain ⟨a,oa⟩ := q.1.1 o
  have z := un_origin w
  have za := (sc_origin q oa).mp z
  have ao : SameRow Q a o :=
    fun t => ⟨fun h => (za t h).elim,fun h => (z t h).elim⟩
  have m := sc_swap w.1 r
  exact ⟨un_shift H T M,un_shift_map w.1 m w.2.1,
    ⟨o,e,s _ _ _ oa ao,w.2.2.1,ei⟩,un_shift_step w.1 m ei fj w.2.2.2.2.2.2.1⟩

/-- The intermediate point of any supplied commuting half-step to the
    incoming contact can serve as the normalized mark. Q and o stay fixed. -/
theorem un_normalize (w : un_marked Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (eu : D e u) (iv : D i v) (uv : H u v) :
    ∃ j N U, H f j ∧ rw_marked Q i o j N (un_turn_sat Q D) U := by
  obtain ⟨j,fj⟩ := p.1.1 f
  obtain ⟨ji,quiet⟩ := un_turn_points w p ei eu iv uv fj
  obtain ⟨N,m,oi,step⟩ := un_move_shift w p ei fj
  obtain ⟨U,g⟩ := un_grid_at w p ei ik ke
  exact ⟨j,N,U,fj,w.1,m,oi,quiet,un_turn_bridge w.2.2.2.2.1 w.1,ji,step,g⟩

theorem un_select (w : un_marked Q e o f M D P) :
    ∃ i k H J, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e ∧
      ∃ j N U, H f j ∧ rw_marked Q i o j N (un_turn_sat Q D) U := by
  obtain ⟨H,J,i,k,_,_,p,ei,ik,ke,eu,iv,uv⟩ := un_incoming w
  exact ⟨i,k,H,J,p,ei,ik,ke,un_normalize w p ei ik ke eu iv uv⟩

/-- Whole-relation equivalence. The two existential marks may differ. -/
theorem un_rows (h : unscaled Q) : rows Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := un_literal.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := un_select w
  exact rw_literal.mpr ⟨_,_,_,_,_,_,r⟩

theorem un_iff : unscaled Q ↔ rows Q := ⟨un_rows,un_weaken⟩

#print axioms un_move_shift
#print axioms un_normalize
#print axioms un_select
#print axioms un_rows
#print axioms un_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
