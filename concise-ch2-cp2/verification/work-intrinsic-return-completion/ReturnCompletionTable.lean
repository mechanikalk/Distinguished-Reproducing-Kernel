import ReturnCompletionBridge
import ReturnCompletionCap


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The measurement test is intrinsic to the marked compact incidence,
    even when a row has several names. -/
theorem lub_carry (a : DistinctAxis (Links K) e) (b : DistinctAxis (Links C) E)
    (d : Bridge (Links K) (Links C) T) (g : T e E) :
    lub_table K e ↔ lub_table C E := by
  constructor
  · rintro ⟨x,r,w⟩
    obtain ⟨_,i⟩ := d.left x
    exact ⟨_,(d.origin i).mp r,(lub_window_bridge a b d g i).mp w⟩
  rintro ⟨y,r,w⟩
  obtain ⟨_,i⟩ := d.right y
  exact ⟨_,(d.origin i).mpr r,(lub_window_bridge a b d g i).mpr w⟩

theorem lub_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    lub_table K e ↔ lub_complete R E F := by
  have a : DistinctAxis (Links K) e := (rf_again h).1.1
  obtain ⟨r,s,T,d,g⟩ := u
  have p := s.1.spine
  apply Iff.trans _ (lub_window_iff r s)
  constructor
  · rintro ⟨x,t,w⟩
    obtain ⟨y,i⟩ := d.left x
    have eq := p.pin ((d.origin i).mp t)
    exact lub_window_forward a s.1.axis d g (eq ▸ i : T x O) w
  intro w
  obtain ⟨x,i⟩ := d.right O
  exact ⟨x,(d.origin i).mpr p.origin,(lub_window_bridge a s.1.axis d g i).mpr w⟩

theorem lub_invariant (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (b : ∃ G, Bridge (Links K) (Links C) G) : lub_table K e ↔ lub_table C E := by
  obtain ⟨_,d,g,_⟩ := (tn_classification h j).1.mp b
  exact lub_carry (rf_again h).1.1 (rf_again j).1.1 d g

#print axioms lub_carry
#print axioms lub_frame
#print axioms lub_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
