import ReturnTurnPin
import ReturnTurnColumns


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {U V G H : X → X → Prop}

/-- The input only asks that every point be moved to the reference
    line by an incidence symmetry that reproduces comparison columns. -/
def tn_reach (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ y D, Bridge Q Q D ∧ tn_column Q D ∧ D x y ∧ Aligned Q e y

theorem tn_test (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (m : sc_pair Q M N) (n : sc_pair Q U V) (xi : M x i) (xj : U x j)
    (s : ∀ y, ev_link Q i y j y) : SameRow Q i j := by
  obtain ⟨b,cal⟩ := pin
  obtain ⟨a,D,d,c,xa,ra⟩ := reach x
  obtain ⟨p,ip⟩ := d.left i
  obtain ⟨q,jq⟩ := d.left j
  have rp := ((ir_pair d m).1.2.2 ⟨x,i,xa,ip,xi⟩ e).mp ra
  have rq := ((ir_pair d n).1.2.2 ⟨x,j,xa,jq,xj⟩ e).mp ra
  obtain ⟨y,fy⟩ := c b
  have link := ev_trans (ev_reverse (fy ip)) (ev_trans (s y) (fy jq))
  have row := tn_distinguish sym zero ax cal rp rq link
  intro k
  obtain ⟨t,kt⟩ := d.left k
  exact (d.edge ip kt).trans ((row t).trans (d.edge jq kt).symm)

/-- Scalar commutation follows at the level of rows. No coordinates,
    scalar operation, continuity or degree is used in the proof. -/
theorem tn_commute (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (d : Bridge Q Q D) (col : tn_column Q D) (m : sc_pair Q M N)
    (xu : D x u) (xi : M x i) (iw : D i w) (uv : M u v) : SameRow Q w v := by
  refine tn_test sym zero ax pin reach (ir_pair d m) m ⟨x,i,xu,iw,xi⟩ uv ?_
  intro j
  obtain ⟨y,fy⟩ := col j
  exact ev_trans (ev_reverse (fy iw)) (tn_action sym m xi uv (fy xu))

theorem tn_turn (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (d : Bridge Q Q D) (col : tn_column Q D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  constructor
  · rintro ⟨i,yi,hit⟩
    obtain ⟨w,iw⟩ := d.left i
    obtain ⟨z,vz⟩ := m.1.1 v
    have row := tn_commute sym zero ax pin reach d col m yv yi iw vz
    exact ⟨z,vz,sym _ _ ((row u).mp (sym _ _ ((d.edge xu iw).mp hit)))⟩
  rintro ⟨z,vz,hit⟩
  obtain ⟨i,yi⟩ := m.1.1 y
  obtain ⟨w,iw⟩ := d.left i
  have row := tn_commute sym zero ax pin reach d col m yv yi iw vz
  exact ⟨i,yi,(d.edge xu iw).mpr (sym _ _ ((row u).mpr (sym _ _ hit)))⟩

#print axioms tn_reach
#print axioms tn_test
#print axioms tn_commute
#print axioms tn_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
