import ReturnEdgeRecord

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- Two ways to repeat a composite can produce a single common incidence.
The start, the outputs and the column are all unmarked. -/
def co_overlap (Q D H : X → X → Prop) :=
  ∃ x y z k, Chain (Chain D H) (Chain D H) x y ∧
    Chain (Chain D D) (Chain H H) x z ∧ Q y k ∧ Q z k

/-- A single target, a single trajectory and one isolated positive answer.
Only the generator of the chosen trajectory is tested against D. -/
def co_trials (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ (∀ z, S z → Q z k → z=a) ∧ co_overlap Q D H

/-- Each point can be aligned by an incidence bridge. Only one bridge
from a perpendicular point to e is tested on products. -/
def co_turns (Q : X → X → Prop) (e o : X) :=
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D

def co_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ er_fresh Q e M ∧
  (∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) ∧ co_turns Q e o ∧
  ∀ D, sc_pair Q D D → co_trials Q e o D

theorem co_trace (m : sc_pair Q H J) (w : ge_walk Q e H S a) :
    ∃ W, sc_run Q e S W ∧ W H e a := by
  obtain ⟨_,r⟩ := ge_follow m w e
  obtain ⟨W,p,q,_⟩ := rb_trace r
  exact ⟨W,p,q⟩

theorem co_axis (t : co_trials Q e o D) : pj_axis Q e o := by
  intro a ra
  rcases t a ra with eq|⟨H,J,S,k,m,w,sa,ak,pin,_⟩
  · exact .inl eq
  obtain ⟨W,r,ea⟩ := co_trace m w
  exact .inr ⟨⟨_,_,sc_pair_run r m,ea⟩,
    fun z row => pin z (rb_layer_row (sc_layer r) row sa) ((row k).mp ak)⟩

theorem co_ref (t : co_trials Q e o D) (ne : e≠o) :
    ∃ S k, sx_layer Q e S ∧ S e ∧ Q e k ∧ ∀ z, S z → Q z k → z=e := by
  obtain ⟨_,_,S,k,m,w,se,ek,pin,_⟩ := (t e (.inl rfl)).resolve_left ne
  obtain ⟨_,r,_⟩ := co_trace m w
  exact ⟨S,k,sc_layer r,se,ek,pin⟩

theorem co_outside (sy : ∀ x y, Q x y → Q y x) (t : co_trials Q e o D)
    (ne : e≠o) : ¬ ∀ y, Aligned Q e y := by
  intro all
  obtain ⟨S,k,r,se,ek,_⟩ := co_ref t ne
  apply r (fun U => ∀ z, U z → Origin Q z) _ _ e se k ek
  · intro z ez y zy
    exact ge_off sy (fun h => h y zy) ez all
  rintro U ih z ⟨y,ny,uy,_⟩
  exact (ny (ih y uy)).elim

#print axioms co_overlap
#print axioms co_trials
#print axioms co_turns
#print axioms co_process
#print axioms co_trace
#print axioms co_axis
#print axioms co_ref
#print axioms co_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
