import ReturnBisectBase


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

open NativeIncidencePlane (Numeral)

/-- Unit steps enumerate exactly the intrinsic projective marks.
    Strict order separates indices, so the enumeration has no repeats. -/
theorem dy_indices (s : Start Q e f o) :
    ∃ N : Nat → X → Prop, lim_sequence N ∧ N 0 o ∧
      (∀ n x, N n x → Projective.Mark Q e x) ∧
      (∀ x, Projective.Mark Q e x → ∃ n, N n x) ∧
      (∀ n m x, N n x → N m x → n=m) ∧
      ∀ n x y, N n x → (N (n+1) y ↔ Projective.plus Q e x e y) := by
  have p := s.1.spine
  have add := p.incidence.projective_plus p.moves
  refine ⟨Numeral Q e f,?_,p.origin,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨x,key,_,only⟩ := Temperature.index_value p n
    exact ⟨x,key,only⟩
  · intro n x nx
    obtain ⟨_,_,mark,only⟩ := Temperature.index_value p n
    exact (only x nx).symm ▸ mark
  · intro x mx
    apply mx (fun z => ∃ n, Numeral Q e f n z) (fun _ hz => ⟨0,hz⟩)
    rintro a b ⟨n,key⟩ next
    exact ⟨n+1,a,key,(add _ _ _).mp next⟩
  · intro n m x nx mx
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => ((Temperature.index_order p s.from_contact mx nx).mpr lt).2 rfl)
      (Nat.le_of_not_gt fun lt => ((Temperature.index_order p s.from_contact nx mx).mpr lt).2 rfl)
  intro n x y nx
  constructor
  · rintro ⟨w,nw,step⟩
    exact (add _ _ _).mpr (ge_rat_num_single p nw nx ▸ step)
  exact fun step => ⟨x,nx,(add _ _ _).mp step⟩

#print axioms dy_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
