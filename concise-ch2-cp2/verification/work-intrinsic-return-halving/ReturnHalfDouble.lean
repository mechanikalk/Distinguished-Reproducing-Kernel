import ReturnHalfBase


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

theorem hr_unit (s : Start Q e f o) : Projective.Mark Q e e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  exact (Projective.Mark.zero p.origin).step
    ((p.incidence.projective_plus p.moves _ _ _).mpr
      (g.commute p.origin (g.plus_zero (.inl rfl) p.origin)))

theorem hr_raise (s : Start Q e f o) (ie : Plus Q e f i e j) : NormLess Q e i j := by
  have p := s.1.spine
  exact lub_lt s ⟨_,lub_cone s (lub_le s (lub_unit_positive s)),ie⟩
    ((norm_strict p ie).mpr p.unit)

theorem hr_bound_excludes (s : Start Q e f o) (bound : hr_bounded Q e f) :
    hr_unbounded Q e f := by
  intro x fx all
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨i,mi,xi⟩ := bound x fx
  obtain ⟨j,ie⟩ := g.sum_exists p.origin mi.radial (adjoint_unit p).1
  have mj := mi.step ((p.incidence.projective_plus p.moves _ _ _).mpr ie)
  exact lub_absurd s (hr_raise s ie) (norm_trans p s.from_contact (all j mj) xi)

/-- Halving a width doubles the unit mark that multiplies it to one. -/
theorem hr_double (s : Start Q e f o) (dd : Plus Q e f d d w)
    (mi : Projective.Mark Q e i) (wi : Times Q e f w i e) :
    ∃ j, Projective.Mark Q e j ∧ Plus Q e f i i j ∧ Times Q e f d j e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr dd).1
  obtain ⟨j,ii⟩ := g.sum_exists p.origin mi.radial mi.radial
  obtain ⟨_,di⟩ := p.product rd mi.radial
  obtain ⟨_,dj⟩ := p.product rd ii.1
  exact ⟨j,mark_add p mi mi ii,ii,
    g.single p.origin (p.left_dist ii di di dj) (p.right_dist dd di di wi) ▸ dj⟩

theorem hr_half (s : Start Q e f o) (step : dy_step Q e a b u v)
    (aw : Plus Q e f a w b) :
    ∃ d, Plus Q e f u d v ∧ Plus Q e f d d w := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨m,⟨d,am,mb⟩,side⟩ := step
  have ad := (p.incidence.projective_plus p.moves _ _ _).mp am
  have md := (p.incidence.projective_plus p.moves _ _ _).mp mb
  obtain ⟨_,dd⟩ := g.sum_exists p.origin am.2.1 am.2.1
  refine ⟨d,?_,g.cancel p.origin (add_chain p ad dd md) aw ▸ dd⟩
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ad
  exact md

#print axioms hr_unit
#print axioms hr_raise
#print axioms hr_bound_excludes
#print axioms hr_double
#print axioms hr_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
