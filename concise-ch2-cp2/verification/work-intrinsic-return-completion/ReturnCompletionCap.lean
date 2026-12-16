import ReturnCompletionWindow
import ReturnCompletionRadial
import ReturnCompletionInterval
import ReturnCompletionInverse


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

/-- Mutual comparison with the unit adds exactly the missing endpoint
    to the set of compact radial readings. -/
theorem lub_cap_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_cap Q e o z ↔ Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormBelow Q e f z e := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  constructor
  · rintro (rad | ⟨ez,ze⟩)
    · obtain ⟨fz,oz,lt⟩ := (lub_radial s).mp rad
      exact ⟨fz,oz,lub_le s lt⟩
    have eq := norm_antisymm p ((test z e).mp ze) ((test e z).mp ez)
    have re : Radial Q e e := .inl rfl
    have oe := lub_nonneg s (x := e) ⟨e,e,adjoint_unit p,p.unit_right re⟩
    exact ⟨eq.symm ▸ adjoint_unit p,eq.symm ▸ oe,(test z e).mp ze⟩
  rintro ⟨fz,oz,ze⟩
  rcases lub_cases h s fz (adjoint_unit p) with lt|ez
  · exact .inl ((lub_radial s).mpr ⟨fz,oz,lt⟩)
  exact .inr ⟨(test e z).mpr ez,(test z e).mpr ze⟩

/-- For a populated set of readings, every upper bound lies above zero.
    An upper bound above the unit already dominates the entire cap. -/
theorem lub_cap_interval (h : rf_law Q e o) (s : Start Q e f o) :
    lub_window Q e o ↔ lub_interval Q e f o := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  constructor
  · rintro win U rad ⟨x,ux⟩
    obtain ⟨a,ca,bound,least⟩ := win U (fun z uz => (lub_radial s).mpr (rad z uz)) ⟨x,ux⟩
    obtain ⟨fa,_,ae⟩ := (lub_cap_iff h s).mp ca
    refine ⟨a,⟨fa,fun z uz => (test z a).mp (bound z uz)⟩,?_⟩
    rintro b ⟨fb,ub⟩
    rcases lub_total h s fb (adjoint_unit p) with be|eb
    · have ob := norm_trans p s.from_contact (rad x ux).2.1 (ub x ux)
      have cb := (lub_cap_iff h s).mpr ⟨fb,ob,be⟩
      exact (test a b).mp (least b cb fun z uz => (test z b).mpr (ub z uz))
    exact norm_trans p s.from_contact ae eb
  rintro c U rad ⟨x,ux⟩
  have bounds := fun z uz => (lub_radial s).mp (rad z uz)
  obtain ⟨a,ua,least⟩ := c U bounds ⟨x,ux⟩
  have oa := norm_trans p s.from_contact (bounds x ux).2.1 (ua.2 x ux)
  have ae := least e ⟨adjoint_unit p,fun z uz => lub_le s (bounds z uz).2.2⟩
  refine ⟨a,(lub_cap_iff h s).mpr ⟨ua.1,oa,ae⟩,fun z uz => (test z a).mpr (ua.2 z uz),?_⟩
  intro b cb ub
  exact (test a b).mpr (least b ⟨((lub_cap_iff h s).mp cb).1,fun z uz => (test z b).mp (ub z uz)⟩)

theorem lub_window_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_window Q e o ↔ lub_complete Q e f :=
  (lub_cap_interval h s).trans (lub_interval_iff h s).symm

#print axioms lub_cap_iff
#print axioms lub_cap_interval
#print axioms lub_window_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
