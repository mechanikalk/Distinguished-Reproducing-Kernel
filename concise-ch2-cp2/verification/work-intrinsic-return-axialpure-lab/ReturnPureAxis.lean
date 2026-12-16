import ReturnCorDatum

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

/-- Right multiplication is a projective scaling on a commutative chart. -/
theorem pure_axis_scale (s : Start Q e f o) (i : RightScale Q e f a x y) :
    ProjectiveScale Q e a x y := by
  obtain ⟨_,_,_,_,g,u,v,t⟩ := i
  have p := s.1.spine
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes u).2,_,_,_,_,g,cx_ab s u,cx_ab s v,t⟩

theorem pure_axis_carry (p : Spine Q e f o) (i : ProjectiveScale Q e a x y)
    (l : Aligned Q k x) : Aligned Q k y := by
  rcases point_origin_split p k with z|n
  · exact ⟨y,.inr (fun ⟨t,v,_⟩ => z t v),fun _ => Iff.rfl⟩
  obtain ⟨_,u⟩ := along_scale p n l
  obtain ⟨_,v⟩ := p.product i.1 u.1
  exact pj_direction (pj_compose p u i v)

/-- Surjectivity rules out a zero multiplier since the unit has a preimage. -/
theorem pure_axis_line (s : Start Q e f o) (cover : Covers (RightScale Q e f a)) :
    LineMotion Q (RightScale Q e f a) := by
  obtain ⟨_,i⟩ := cover.2 e
  have p := s.1.spine
  have n : ¬ Origin Q a := fun z => p.unit ((pj_zero p z (pure_axis_scale s i)).symm ▸ p.origin)
  refine ⟨cover.1,cover.2,?_⟩
  intro x y h k
  have u := pure_axis_scale s h
  obtain ⟨_,_,_,v⟩ := undo_scale p u n
  exact ⟨pure_axis_carry p u,pure_axis_carry p v⟩

theorem pure_axis_pair (s : Start Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, sc_pair Q (RightScale Q e f a) (RightScale Q e f b) := by
  obtain ⟨b,u,v,w⟩ := pj_right_pair s.1.spine ra na
  refine ⟨b,pure_axis_line s u,pure_axis_line s v,?_⟩
  intro x y i j xi yj
  exact (identity_probe _ _).symm.trans
    ((w xi yj Eq (identity_dilation Q)).trans (identity_probe _ _))

theorem pure_axis (s : Start Q e f o) : pj_axis Q e o := by
  intro a ra
  have p := s.1.spine
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨_,u⟩ := pure_axis_pair s ra n
  exact .inr ⟨⟨_,_,u,RightScale.axis p (p.unit_left ra)⟩,
    fun b l => p.axis ra (fun t => (l t).symm)⟩

#print axioms pure_axis_scale
#print axioms pure_axis_carry
#print axioms pure_axis_line
#print axioms pure_axis_pair
#print axioms pure_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
