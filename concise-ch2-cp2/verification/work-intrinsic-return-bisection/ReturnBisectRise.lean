import ReturnBisectSup
import ReturnBisectFamily
import ReturnBisectMarks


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

/-- Each term of a radial sequence can be compared separately.
    The zero-path test decides whether they all lie below the midpoint. -/
theorem dy_rise (h : rf_law Q e o) (s : Start Q e f o) (full : dy_full Q e o) :
    lim_rise Q e f o := by
  intro S seq read _
  obtain ⟨a,sa,_⟩ := seq 0
  apply dy_sup h s full ⟨a,0,sa⟩
  · rintro z ⟨n,nz⟩
    obtain ⟨fz,oz,ze⟩ := (lub_radial s).mp (read n z nz)
    exact ⟨fz,oz,lub_le s ze⟩
  intro m fm
  have dec (n : Nat) : (∀ z, S n z → NormBelow Q e f z m) ∨
      ¬ (∀ z, S n z → NormBelow Q e f z m) := by
    obtain ⟨z,nz,pin⟩ := seq n
    rcases lub_decide_le h s ((lub_radial s).mp (read n z nz)).1 fm with yes|no
    · exact .inl (fun w nw => (pin w nw).symm ▸ yes)
    exact .inr (fun all => no (all z nz))
  rcases lim_or_all (dy_logic s full) _ dec with yes|no
  · left
    rintro z ⟨n,nz⟩
    exact yes n z nz
  exact .inr (fun all => no (fun n z nz => all z ⟨n,nz⟩))

theorem dy_equiv (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ lim_strict Q e f o :=
  (dy_chain_iff h s).trans (Iff.trans ⟨dy_rise h s,dy_from h s⟩ (lim_rise_iff h s))

theorem dy_marks (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ dy_marked Q e o :=
  (dy_chain_iff h s).trans (dy_mark_iff s).symm

#print axioms dy_rise
#print axioms dy_equiv
#print axioms dy_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
