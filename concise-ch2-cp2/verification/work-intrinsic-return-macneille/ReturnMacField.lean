import ReturnMacSpan
import ReturnMacBall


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

/-- An additively closed scalar domain containing every output of
    either signed kernel must already contain the whole scalar line. -/
theorem mc_field (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (sub : ∀ d, U d → Radial Q e d)
    (add : ∀ x y z, U x → U y → Plus Q e f x y z → U z) :
    ((∀ x y d, K x y d → U d) ∨ (∀ x y d, L x y d → U d)) ↔
      ∀ d, U d ↔ Radial Q e d := by
  constructor
  · intro covers d
    refine ⟨sub d,mc_span s ?_ add⟩
    intro x a b xx ax
    rcases covers with c|c
    · obtain ⟨i,j,k⟩ := (mc_output h s obs b).1.mpr ⟨x,a,xx,ax⟩
      exact c i j b k
    obtain ⟨i,j,l⟩ := (mc_output h s obs b).2.mpr ⟨x,a,xx,ax⟩
    exact c i j b l
  intro all
  left
  intro x y d k
  obtain ⟨_,_,_,m⟩ := (mc_output h s obs d).1.mp ⟨x,y,k⟩
  exact (all d).mpr (product_axis m)

/-- Closure under addition of exact outputs is equivalent to every
    scalar being an exact output. Each sign has this same criterion. -/
theorem mc_full_iff (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (P : X → X → X → Prop) (side : Agree P K ∨ Agree P L) :
    (∀ x y z, (∃ i j, P i j x) → (∃ i j, P i j y) → Plus Q e f x y z → ∃ i j, P i j z)
      ↔ (∀ d, Radial Q e d → ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) := by
  have image (d : X) : (∃ i j, P i j d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d := by
    rcases side with p|p
    · exact (exists_congr fun i => exists_congr fun j => p i j d).trans (mc_output h s obs d).1
    exact (exists_congr fun i => exists_congr fun j => p i j d).trans (mc_output h s obs d).2
  constructor
  · intro add d rd
    apply (image d).mp
    exact mc_span s (U:=fun z => ∃ i j, P i j z)
      (fun x a b xx ax => (image b).mpr ⟨x,a,xx,ax⟩) add rd
  intro all x y z _ _ xy
  have p := s.1.spine
  exact (image z).mpr (all z ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.2.1)

#print axioms mc_field
#print axioms mc_full_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
