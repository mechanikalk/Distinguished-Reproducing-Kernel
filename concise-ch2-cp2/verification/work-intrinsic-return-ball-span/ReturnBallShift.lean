import ReturnBallBase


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

theorem bs_trace_shift (s : Start Q e f o) (tu : Adjoint Q e f t u)
    (sum : Plus Q e f t u d) (fa : Adjoint Q e f a a)
    (ta : Plus Q e f t a v) (da : Plus Q e f d a j)
    (ej : NormBelow Q e f e j) (oa : NormLess Q e o a) : bs_half Q e f v := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨w,ua⟩ := g.sum_exists p.origin tu.1 fa.1
  obtain ⟨b,ja⟩ := g.sum_exists p.origin da.1 fa.1
  have tw := add_chain p sum ua da
  have wv := add_chain p (g.commute p.origin tw) ta ja
  have jb := (lub_add_shift s (g.plus_zero da.1 p.origin) ja).mpr oa
  exact ⟨w,b,tu.add p fa ta ua,g.commute p.origin wv,
    norm_strict_right p s.from_contact ej jb⟩

theorem bs_next (s : Start Q e f o) (test : bs_half Q e f t)
    (te : Plus Q e f t e v) : bs_half Q e f v := by
  have p := s.1.spine
  obtain ⟨u,d,tu,sum,ed⟩ := test
  obtain ⟨j,de⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin sum.1 (adjoint_unit p).1
  exact bs_trace_shift s tu sum (adjoint_unit p) te de
    (norm_trans p s.from_contact (lub_le s ed) (lub_le s (hr_raise s de))) (lub_unit_positive s)

theorem bs_above (s : Start Q e f o) (ea : NormBelow Q e f e a) : bs_half Q e f a := by
  have p := s.1.spine
  have fa := mc_right s (adjoint_unit p) ea
  have oa := norm_strict_left p s.from_contact (lub_unit_positive s) ea
  have g := Seed.moves p.incidence p.moves
  obtain ⟨b,aa⟩ := g.sum_exists p.origin fa.1 fa.1
  exact ⟨a,b,fa,aa,norm_strict_right p s.from_contact ea
    ((lub_add_shift s (g.plus_zero fa.1 p.origin) aa).mpr oa)⟩

/-- Translate t by a self-adjoint scalar a. Both a and t+a then
    satisfy the half-plane comparison. No bound by numerals is used. -/
theorem bs_shift (h : rf_law Q e o) (s : Start Q e f o) (rt : Radial Q e t) :
    ∃ a v, Plus Q e f t a v ∧ bs_half Q e f a ∧ bs_half Q e f v := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have ee := norm_refl p fe.1
  obtain ⟨u,tu⟩ := adjoint_exists p rt
  obtain ⟨d,sum⟩ := g.sum_exists p.origin rt tu.1
  have fd := tu.add p (tu.reverse p) sum (g.commute p.origin sum)
  have choose : ∃ a j, Plus Q e f d a j ∧ NormBelow Q e f e a ∧ NormBelow Q e f e j := by
    rcases lub_total h s (adjoint_zero p) fd with od|do'
    · obtain ⟨j,de⟩ := g.sum_exists p.origin fd.1 fe.1
      exact ⟨e,j,de,ee,⟨d,lub_cone s od,g.commute p.origin de⟩⟩
    obtain ⟨a,da⟩ := g.solve p.origin fd.1 fe.1
    have fa := norm_fixed_gap p fd fe da
    exact ⟨a,e,da,(norm_add_iff p (g.commute p.origin da) (g.plus_zero fa.1 p.origin)).mpr do',ee⟩
  obtain ⟨a,j,da,ea,ej⟩ := choose
  have fa := mc_right s fe ea
  obtain ⟨v,ta⟩ := g.sum_exists p.origin rt fa.1
  exact ⟨a,v,ta,bs_above s ea,bs_trace_shift s tu sum fa ta da ej
    (norm_strict_left p s.from_contact (lub_unit_positive s) ea)⟩

#print axioms bs_trace_shift
#print axioms bs_next
#print axioms bs_above
#print axioms bs_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
