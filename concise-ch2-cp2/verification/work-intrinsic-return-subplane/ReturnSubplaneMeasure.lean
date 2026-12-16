import ReturnSubplaneMetric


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

theorem gp_quadrance (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool) :
    ir_carry (gp_grid Q e f R E F T)
      (Projective.quadrance Q e sign) (Projective.quadrance R E sign) := by
  intro x y z v w r g j l
  constructor
  · rintro ⟨a,u⟩
    obtain ⟨a',b',aa,bb,k⟩ := gp_measure s t m sign g j u
    have eq := gp_single m aa (gp_grid_left s t m l (gp_left m aa))
    exact ⟨b',eq ▸ k⟩
  rintro ⟨a,u⟩
  obtain ⟨b,c,p,bb,cc⟩ := (gp_metric_range s t m sign g j).mp u
  have eq := gp_inj m bb (gp_grid_right s t m l (gp_right m bb))
  exact ⟨c,eq ▸ p⟩

theorem gp_spread (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool) :
    ir_carry (gp_grid Q e f R E F T)
      (Projective.spread Q e sign) (Projective.spread R E sign) := by
  intro x y z v w r g j l
  constructor
  · rintro ⟨a,u⟩
    obtain ⟨a',b',aa,bb,k⟩ := gp_measure s t m sign g j u
    have eq := gp_single m bb (gp_grid_left s t m l (gp_left m bb))
    exact ⟨a',eq ▸ k⟩
  rintro ⟨a,u⟩
  obtain ⟨b,c,p,bb,cc⟩ := (gp_metric_range s t m sign g j).mp u
  have eq := gp_inj m cc (gp_grid_right s t m l (gp_right m cc))
  exact ⟨b,eq ▸ p⟩

#print axioms gp_quadrance
#print axioms gp_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
