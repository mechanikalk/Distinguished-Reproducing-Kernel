import ReturnTurnProjection
import ReturnTurnCommute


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

/-- The ambient conditions use projection and column reproduction. -/
def tn_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
    pj_axis Q e o ∧ tn_project Q e ∧ tn_reach Q e

/-- One unit is distinguishable and each comparison can be made at e. -/
def tn_input (Q : X → X → Prop) (e o : X) :=
  tn_base Q e o ∧ ev_unit Q e ∧ ev_cover Q e

/-- The stronger simultaneous calibration of both reference arguments. -/
def tn_law (Q : X → X → Prop) (e o : X) :=
  tn_base Q e o ∧ ∃ b, rf_gauge Q e b

theorem tn_recover (g : tn_base Q e o) (pin : ev_unit Q e) :
    sc_base Q e o ∧ pj_axis Q e o := by
  obtain ⟨sym,thin,zero,sh,ax,proj,reach⟩ := g
  refine ⟨⟨sym,thin,zero,sh,?_,tn_split sym zero sh ax proj⟩,ax⟩
  intro x
  obtain ⟨y,D,d,col,xy,ry⟩ := reach x
  exact ⟨y,D,tn_turn sym zero ax pin reach d col,xy,ry⟩

theorem tn_base_of (h : ev_input Q e o) : tn_base Q e o := by
  have g := h.1
  have ax := h.2.1
  refine ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,ax,tn_project_of g ax,?_⟩
  intro x
  obtain ⟨y,D,d,xy,ry⟩ := g.2.2.2.2.1 x
  exact ⟨y,D,ev_bridge g.1 d,tn_column_of h d,xy,ry⟩

/-- Keep the derivation of the kernels independent of the converse. -/
theorem tn_derive (h : tn_input Q e o) : ev_input Q e o := by
  obtain ⟨g,pin,all⟩ := h
  obtain ⟨s,a⟩ := tn_recover g pin
  exact ⟨s,a,all,pin⟩

theorem tn_input_iff : tn_input Q e o ↔ ev_input Q e o :=
  ⟨tn_derive,fun h => ⟨tn_base_of h,h.2.2.2,h.2.2.1⟩⟩

theorem tn_law_iff : tn_law Q e o ↔ rf_law Q e o := by
  constructor
  · rintro ⟨g,b,r⟩
    obtain ⟨s,a⟩ := tn_recover g ⟨b,r.1⟩
    exact ⟨s,a,b,r⟩
  exact fun h => ⟨tn_base_of (rf_forward h).1,h.2.2⟩

theorem tn_forward (h : tn_law Q e o) : tn_input Q e o :=
  tn_input_iff.mpr (rf_forward (tn_law_iff.mp h)).1

theorem tn_turn_iff (h : tn_input Q e o) :
    sc_turn Q D ↔ Bridge Q Q D ∧ tn_column Q D := by
  have g := tn_input_iff.mp h
  obtain ⟨sym,_,zero,_,ax,_,reach⟩ := h.1
  exact ⟨fun d => ⟨ev_bridge sym d,tn_column_of g d⟩,
    fun d => tn_turn sym zero ax h.2.1 reach d.1 d.2⟩

theorem tn_start : tn_input Q e o ↔ ∃ f, Start Q e f o :=
  tn_input_iff.trans ev_start

#print axioms tn_base
#print axioms tn_input
#print axioms tn_law
#print axioms tn_recover
#print axioms tn_base_of
#print axioms tn_derive
#print axioms tn_input_iff
#print axioms tn_law_iff
#print axioms tn_forward
#print axioms tn_turn_iff
#print axioms tn_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
