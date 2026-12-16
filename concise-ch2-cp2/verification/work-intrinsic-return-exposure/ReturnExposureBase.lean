import ReturnProjectivityDegree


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

/-- The same comparison with every probe on which y has no reading. -/
def ev_step (Q : X → X → Prop) (x y u : X) :=
  ∀ k, sx_quiet Q k y → Same Q k x u

/-- Tests of an ordered pair that depend only on those comparisons.
    The diagonal has one value. -/
def ev_test (Q A : X → X → Prop) :=
  (∀ x y u, ev_step Q x y u → A x y → A u y) ∧
  (∀ x y v, ev_step Q y x v → A x y → A x v) ∧
  ∀ x y, A x x → A y y

def ev_link (Q : X → X → Prop) (x y u v : X) :=
  ∀ A, ev_test Q A → A x y → A u v

theorem ev_refl (Q : X → X → Prop) (x y : X) : ev_link Q x y x y := fun _ _ a => a

theorem ev_trans (a : ev_link Q x y u v) (b : ev_link Q u v s t) :
    ev_link Q x y s t := fun A h g => b A h (a A h g)

theorem ev_back (s : ev_step Q x y u) : ev_step Q u y x :=
  fun k q t rt => (s k q t rt).symm

theorem ev_reverse (r : ev_link Q x y u v) : ev_link Q u v x y := by
  intro A h a
  exact r (fun b c => A b c → A x y)
    ⟨fun l i j s g m => g (h.1 j i l (ev_back s) m),
     fun l i j s g m => g (h.2.1 l j i (ev_back s) m),
     fun i j g m => g (h.2.2 j i m)⟩ (fun m => m) a

theorem ev_swap (r : ev_link Q x y u v) : ev_link Q y x v u := by
  intro A h a
  exact r (fun b c => A c b)
    ⟨fun i j l => h.2.1 j i l,fun i j l => h.1 j i l,h.2.2⟩ a

theorem ev_flat (Q : X → X → Prop) (x y : X) : ev_link Q x x y y :=
  fun _ h => h.2.2 x y

#print axioms ev_step
#print axioms ev_test
#print axioms ev_link
#print axioms ev_refl
#print axioms ev_trans
#print axioms ev_back
#print axioms ev_reverse
#print axioms ev_swap
#print axioms ev_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
