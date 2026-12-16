import ReturnSubplaneBase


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

theorem gp_zero (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    T o O := by
  have p := s.1.spine
  have q := t.1.spine
  have a := Seed.moves p.incidence p.moves
  have b := Seed.moves q.incidence q.moves
  obtain ⟨u,i⟩ := gp_total m (zero_axis p.origin)
  have k := (gp_add m (gp_one m) i (gp_one m)).mp (a.plus_zero (.inl rfl) p.origin)
  exact (b.cancel q.origin k (b.plus_zero (.inl rfl) q.origin)) ▸ i

theorem gp_origin (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') : Origin Q x ↔ Origin R x' := by
  have p := s.1.spine
  have q := t.1.spine
  have z := gp_zero s t m
  constructor
  · intro u
    have l : T x O := (p.pin u).symm ▸ z
    exact (gp_single m l i) ▸ q.origin
  intro v
  have r : T o x' := (q.pin v).symm ▸ z
  exact (gp_inj m r i) ▸ p.origin

#print axioms gp_zero
#print axioms gp_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
