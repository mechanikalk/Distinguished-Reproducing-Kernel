import ReturnHalfEmpty
import ReturnHalfDistance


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

/-- A chain of nondegenerate intervals, with an explicit exclusion
    witness for every point of the whole plane. -/
theorem hr_miss_all (h : rf_law Q e o) (s : Start Q e f o) (listed : hr_listed X) :
    ∃ D, dy_chain Q e o D ∧ (∀ a b, D a b → NormLess Q e a b) ∧
      ∀ x, ∃ a b, D a b ∧ ¬ dy_in Q e a b x := by
  obtain ⟨g,all⟩ := listed
  let S := fun n x => (dy_in Q e o e (g n) ∧ x=g n) ∨ (¬ dy_in Q e o e (g n) ∧ x=o)
  have seq : lim_sequence S := by
    intro n
    rcases hr_decide h s (g n) with yes|no
    · exact ⟨g n,.inl ⟨yes,rfl⟩,fun _ w => (w.resolve_right (fun q => q.1 yes)).2⟩
    exact ⟨o,.inr ⟨no,rfl⟩,fun _ w => (w.resolve_left (fun q => no q.1)).2⟩
  have fixed : ∀ n x, S n x → Adjoint Q e f x x := by
    rintro n x (⟨hx,rfl⟩|⟨_,rfl⟩)
    · exact hr_member s hx
    exact adjoint_zero s.1.spine
  obtain ⟨W,path,miss⟩ := hr_avoid h s S seq fixed
  refine ⟨_,dy_path_chain s path,?_,?_⟩
  · rintro a b ⟨_,ab⟩
    exact (dy_valid s path ab).2.2
  intro x
  obtain ⟨n,eq⟩ := all x
  subst x
  rcases hr_decide h s (g n) with yes|no
  · obtain ⟨j,a,b,w,m⟩ := miss n _ (.inl ⟨yes,rfl⟩)
    exact ⟨a,b,⟨j,w⟩,m⟩
  exact ⟨o,e,⟨0,path.1⟩,no⟩

#print axioms hr_miss_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
