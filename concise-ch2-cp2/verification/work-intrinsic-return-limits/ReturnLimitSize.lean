import ReturnLimitBase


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

/-- Send each point name to the nonnegative square root of its diagonal
    pairing in a frame. This map fixes nonnegative scalar values. -/
def lim_size (R : Y → Y → Prop) (E F : Y) (T : X → Y → Prop) (x : X) (z : Y) :=
  ∃ y d, T x y ∧ Projective.pairing R E y y d ∧ SquareValue R E F z ∧ Times R E F z z d

theorem lim_size_self (s : Start R E F O) (a : T x z') (sz : SquareValue R E F z') :
    lim_size R E F T x z' := by
  have p := s.1.spine
  have fz := norm_square_fixed p sz
  obtain ⟨d,zz⟩ := p.product fz.1 fz.1
  exact ⟨z',d,a,line_pair p fz.1 fz zz,sz,zz⟩

theorem lim_size_batch (h : rf_law R E O) (s : Start R E F O)
    (a : DistinctAxis Q e) (d : Bridge Q R T) (g : T e E) (fin : Batch U) :
    Batch (fun z => ∃ x, U x ∧ lim_size R E F T x z) := by
  have p := s.1.spine
  apply lub_rad_send (lim_size R E F T) fin
  intro x
  obtain ⟨y,i⟩ := d.left x
  obtain ⟨c,_,yy,_⟩ := pair_value p y y
  obtain ⟨z,sz,zz⟩ := ge_root h s (diagonal_square p s.from_contact yy)
  refine ⟨z,⟨y,c,i,yy,sz,zz⟩,?_⟩
  rintro w ⟨u,b,j,uu,sw,ww⟩
  obtain ⟨v,k⟩ := d.right c
  have uc := (ir_carry_pairing a s.1.axis d g j j k).mp
    ((ir_carry_pairing a s.1.axis d g i i k).mpr yy)
  obtain rfl := pair_unique p uu uc
  exact ordered_heat_root_unique p (cx_ab s) sw sz ww zz

#print axioms lim_size
#print axioms lim_size_self
#print axioms lim_size_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
