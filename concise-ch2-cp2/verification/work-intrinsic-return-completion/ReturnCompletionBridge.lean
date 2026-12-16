import ReturnCompletionWindow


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

/-- The order test transports its diagonal and sum witnesses, without
    requiring the two tables to have the same names for their rows. -/
theorem lub_bridge_norm (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (i : T x x') (j : T y y') :
    NormTest Q e x y ↔ NormTest R E x' y' :=
  ir_carry_exists d fun h => ir_carry_exists d fun r =>
    and_congr (ir_carry_pairing a b d g h h r) (ir_carry_plus a b d g i r j)

theorem lub_bridge_read (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (i : T x x') :
    (∃ u, Projective.quadrance Q e true o u x) ↔
    (∃ v, Projective.quadrance R E true O v x') :=
  ir_carry_exists d fun h => ir_carry_quadrance a b d g true z h i

theorem lub_bridge_cap (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (i : T x x') :
    lub_cap Q e o x ↔ lub_cap R E O x' :=
  or_congr (lub_bridge_read a b d g z i)
    (and_congr (lub_bridge_norm a b d g g i) (lub_bridge_norm a b d g i g))

/-- Pull the set of readings back by existence of a related member.
    This also works when the set contains just one of several names
    for a row. Push its least upper bound forward along the bridge. -/
theorem lub_window_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O)
    (h : lub_window Q e o) : lub_window R E O := by
  intro V read nonempty
  let U := fun x => ∃ y, T x y ∧ V y
  have source : ∀ x, U x → ∃ u, Projective.quadrance Q e true o u x := by
    rintro _ ⟨y,i,v⟩
    exact (lub_bridge_read a b d g z i).mpr (read y v)
  obtain ⟨y,vy⟩ := nonempty
  obtain ⟨x,xy⟩ := d.right y
  obtain ⟨l,cap,upper,least⟩ := h U source ⟨x,y,xy,vy⟩
  obtain ⟨L,lL⟩ := d.left l
  refine ⟨L,(lub_bridge_cap a b d g z lL).mp cap,?_,?_⟩
  · intro y hy
    obtain ⟨x,i⟩ := d.right y
    exact (lub_bridge_norm a b d g i lL).mp (upper x ⟨y,i,hy⟩)
  intro B val bound
  obtain ⟨r,rB⟩ := d.right B
  apply (lub_bridge_norm a b d g lL rB).mp
  apply least r ((lub_bridge_cap a b d g z rB).mpr val)
  rintro _ ⟨y,i,v⟩
  exact (lub_bridge_norm a b d g i rB).mpr (bound y v)

theorem lub_window_bridge (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) :
    lub_window Q e o ↔ lub_window R E O :=
  ⟨lub_window_forward a b d g z,lub_window_forward b a d.flip g z⟩

#print axioms lub_bridge_norm
#print axioms lub_bridge_read
#print axioms lub_bridge_cap
#print axioms lub_window_forward
#print axioms lub_window_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
