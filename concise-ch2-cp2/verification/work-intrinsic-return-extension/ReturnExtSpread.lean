import ReturnExtSample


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- A single live match determines both branches of the given
    motion. U and V agree with the original witnesses. -/
theorem ex_spread (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (nx : ¬ Origin (Links K) x) (xy : M x y) (u : sc_pair (Links K) U V)
    (d : sc_pair (Links K) D D) (xz : U x z) (bz : V b z) (by' : D b y)
    (pad : ∀ x y z, D x y → SameRow (Links K) y z → T x z) :
    (∀ x y, M x y → ∃ z b, U x z ∧ V b z ∧ T b y) ∧
    (∀ x y, N x y → ∃ z b, V x z ∧ U b z ∧ T b y) := by
  have l := mi_lift r u
  have f := linked_join (linked_join l (linked_reverse l.swap)) (mi_lift r d)
  have match' : Chain (Chain U (Reverse V)) D x y := ⟨b,⟨z,xz,bz⟩,by'⟩
  obtain ⟨left,right⟩ := script_sign_determine r (mi_lift r m) f nx xy match' (fun _ => Iff.rfl)
  constructor
  · intro i j ij
    obtain ⟨k,g⟩ := f.1.1 i
    have row := left _ _ _ ij g
    obtain ⟨b',⟨z',a,c⟩,h⟩ := g
    exact ⟨z',b',a,c,pad b' k j h (fun w => (row w).symm)⟩
  intro i j ij
  obtain ⟨k,g⟩ := f.2.1.1 i
  have row := right _ _ _ ij g
  obtain ⟨b',⟨z',a,c⟩,h⟩ := g
  exact ⟨z',b',a,c,pad b' k j h (fun w => (row w).symm)⟩

theorem ex_global (r : ReturnsAt K e f o)
    (pad : ∀ D, H D → sc_pair (Links K) D D ∧
      ∃ T, H T ∧ ∀ x y z, D x y → SameRow (Links K) y z → T x z) :
    ex_sample (Links K) H ↔ ex_whole (Links K) H := by
  constructor
  · intro h M N m
    obtain ⟨_,_,U,V,D,_,_,nx,xy,u,t,xz,bz,by'⟩ := h M N m
    obtain ⟨d,T,ht,pass⟩ := pad D t
    exact ⟨U,V,T,u,ht,ex_spread r m nx xy u d xz bz by' pass⟩
  exact fun h => ex_pick r.spine.unit (ex_local h)

theorem ex_global_one (r : ReturnsAt K e f o) :
    ex_sample (Links K) (fun D => sc_pair (Links K) D D) ↔
      ex_whole (Links K) (fun D => sc_pair (Links K) D D) := by
  apply ex_global r
  intro D d
  exact ⟨d,_,sc_join d (ex_rows (fun _ _ => links_swap)),fun _ y _ a row => ⟨y,a,row⟩⟩

theorem ex_global_two (r : ReturnsAt K e f o) :
    ex_sample (Links K) (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C) ↔
      ex_whole (Links K) (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C) := by
  apply ex_global r
  rintro D ⟨C,c,h⟩
  exact ex_pad (fun _ _ => links_swap) c h

#print axioms ex_spread
#print axioms ex_global
#print axioms ex_global_one
#print axioms ex_global_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
