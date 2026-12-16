import ReturnPureActionPartner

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- With the same incidence and unit, every exact action yields the
    same two readings. The witnesses of the action need not be unique. -/
theorem pure_act_agrees (s : Start Q e f o) (g : rf_exact Q A) :
    Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) ∧
    Agree (rf_partner Q A e) (rf_partner Q (Deflect Q e) e) := by
  have p := s.1.spine
  have anc := s.from_contact
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p anc ab g
  have values : Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) := by
    intro x y z
    obtain ⟨v,_,val,uniq⟩ := pure_act_value s x y
    obtain ⟨_,_,_,xy,plus,aa,ac⟩ := (pure_act_formula s).mp val
    have a : rf_value Q A e x y v :=
      pure_act_cube p anc ab r ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr plus⟩ aa ac
    have m := pure_act_pull p anc ab r x y
    obtain ⟨_,_,_,u⟩ := ev_uniform p ab m
    constructor
    · intro h
      have eq := (u _ ((rf_unit p anc ab m).mp h)).trans (u _ ((rf_unit p anc ab m).mp a)).symm
      subst z
      exact @val
    intro h
    have eq := uniq _ h
    subst z
    exact @a
  refine ⟨values,?_⟩
  intro x y z
  apply exists_congr
  intro t
  have cycle := (rf_cycle_iff p anc r (x:=x) (t:=t)).trans
    (rf_cycle_iff p anc (rf_example p anc)).symm
  obtain ⟨c,_,val,_⟩ := pure_act_value s t y
  have m := pure_act_pull p anc ab r t y
  have measure := (rf_unit p anc ab m).mp ((values t y c).mpr val)
  have inv := (rf_inverse_iff p anc ab m (z:=z)).trans
    ((ev_undo_iff p ab m measure).trans (pure_act_inverse s val).symm)
  exact ⟨fun h => ⟨cycle.mp h.1,inv.mp h.2⟩,fun h => ⟨cycle.mpr h.1,inv.mpr h.2⟩⟩

#print axioms pure_act_agrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
