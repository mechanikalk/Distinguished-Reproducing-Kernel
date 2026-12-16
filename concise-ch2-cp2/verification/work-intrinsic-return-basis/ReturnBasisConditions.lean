import ReturnBasisBack
import ReturnBasisSolve
import ReturnBasisTurn
import ReturnBasisContact
import ReturnBasisShift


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

/-- All these tests make sense without a distinguished isolated row.
    The local returns may use different lengths for every pair. -/
def rb_constraints (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a

theorem rb_selected (h : rb_constraints Q e o) :
    ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a := by
  intro x
  obtain ⟨y,D,d,xy,k⟩ := h.2.2.2 x
  exact ⟨y,D,rb_turn_of h.1 d,xy,k⟩

theorem rb_conditions (g : ir_base Q e o) (c : sc_cycle Q e o) :
    rb_constraints Q e o := by
  have address := rb_address_of g c
  obtain ⟨sym,zero,sh,turn,_⟩ := id g
  have law := rb_local_of g c
  have ax := rb_orbit sym zero (sc_live sym sh) law
  refine ⟨sym,rb_shift_of sym zero sh turn ax,law,?_⟩
  intro x
  obtain ⟨y,D,d,xy,al⟩ := turn x
  obtain ⟨u,a,ue,r,s⟩ := address _ (rb_contact_reverse d)
  obtain ⟨T,t,inc⟩ := rb_saturate sym d
  exact ⟨y,T,t,inc _ _ xy,al,u,a,inc _ _ ue,r,s⟩

theorem rb_clean (g : ir_base Q e o) (c : sc_cycle Q e o) (x : X) : ¬ Q x x := by
  obtain ⟨Y,R,G,E,F,O,d,_,_,_,st,_⟩ := ir_solve g c
  obtain ⟨r,s,_⟩ := sx_dual st
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨u,du⟩ := d.left x
  exact fun h => Polar.clean p anc u ((s _ _).mp ((d.edge du du).mp h))

theorem rb_at_origin (h : rb_constraints Q e o) (zero : Origin Q o) :
    ir_base Q e o ∧ sc_cycle Q e o := by
  have selected := rb_selected h
  obtain ⟨sym,sh,law,_⟩ := h
  have ne := rb_shift_live sym sh
  have ax := rb_orbit sym zero ne law
  have turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,al,_⟩ := selected x
    exact ⟨y,D,d,xy,al⟩
  have step := rb_shift_step sym zero sh turn ax
  have ref := rb_reference sym zero ne step (rb_return zero ne law)
  refine rb_solve sym zero ne step turn (rb_contact_selected sym zero ne ax ?_) law
  intro x
  obtain ⟨y,D,d,xy,al,u,a,ue,ra,same⟩ := selected x
  exact ⟨y,D,d,xy,al,u,ue,rb_contact_of_same sym zero ne ax ref ra same⟩

#print axioms rb_constraints
#print axioms rb_selected
#print axioms rb_conditions
#print axioms rb_clean
#print axioms rb_at_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
