import ReturnHalfDistance
import ReturnHalfZero
import ReturnHalfThermal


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

/-- Any upper bound of all marks would have a positive reciprocal
    lying beside zero in every member of the same chain. -/
theorem hr_single_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔ hr_unbounded Q e f := by
  refine ⟨?_,hr_single_of h s⟩
  intro one x fx all
  have p := s.1.spine
  have ox := norm_strict_left p s.from_contact (lub_unit_positive s) (all e (hr_unit s))
  obtain ⟨y,_,_,xy,_,_⟩ := p.two_sided_inverse fx.1 (lub_live s ox)
  have oy := lub_pos_inv s ox xy
  obtain ⟨D,d,zero,read⟩ := hr_zero_chain h s
  apply oy.2
  apply one D d o y zero
  intro a b ab
  obtain ⟨eq,ob,i,mi,bi⟩ := read a b ab
  subst a
  exact ⟨oy.1,(norm_test p s.from_contact _ _).mpr
    ((lub_inv_le s oy ob (cx_ab s xy) bi).mpr (all i mi))⟩

/-- Excluding an explicit rival yields an actual bounding mark,
    without passing from double negation to existence. -/
theorem hr_finite_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_finite Q e o ↔ hr_bounded Q e f := by
  refine ⟨?_,hr_finite_of h s⟩
  intro sep x fx
  have p := s.1.spine
  rcases lub_cases h s (adjoint_zero p) fx with ox|xo
  · obtain ⟨y,_,_,xy,_,_⟩ := p.two_sided_inverse fx.1 (lub_live s ox)
    have oy := lub_pos_inv s ox xy
    obtain ⟨D,d,zero,read⟩ := hr_zero_chain h s
    obtain ⟨a,b,ab,miss⟩ := sep D d o y zero (fun eq => oy.2 eq.symm)
    obtain ⟨eq,ob,i,mi,bi⟩ := read a b ab
    subst a
    refine ⟨i,mi,?_⟩
    rcases lub_total h s fx (mark_fixed p mi) with xi|ix
    · exact xi
    exact False.elim (miss ⟨oy.1,(norm_test p s.from_contact _ _).mpr
      ((lub_inv_le s oy ob (cx_ab s xy) bi).mpr ix)⟩)
  exact ⟨o,Projective.Mark.zero p.origin,xo⟩

theorem hr_radial (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    Range.Unique K ↔ hr_finite (Links K) e o :=
  (hr_fixed_iff h s r).trans (hr_finite_iff h s).symm

theorem hr_cooling (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_finite (Links K) e o ∧ b < a :=
  (hr_thermal h s r pos).trans (and_congr (hr_finite_iff h s).symm Iff.rfl)

#print axioms hr_single_iff
#print axioms hr_finite_iff
#print axioms hr_radial
#print axioms hr_cooling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
