import NativeTriangleSeparate
import NativeTriangleUnit

/-! Commutativity and full separation follow from reciprocity against one unit, one equilateral point and separation of antipodes. No bound on the number of turns is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def TriangleFrame (A : X → X → X → Prop) (Q : X → X → Prop) (e o i : X) :=
  UnitReciprocity A Q e ∧ Radial Q e i ∧ EquilateralAt A e o i ∧ SeparateOpposites A Q e i

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem triangle_abelian (r : UnitReciprocity A Q e) (phase : AxialPhase Q e f o i)
    (sep : SeparateOpposites A Q e i) : Abelian Q e f := by
  have p := h.spine
  have m : NormsCentral Q e f := (symmetric_iff h vA).mp ((unit_reciprocity h vA).mp r)
  have comm {x y} (a : Adjoint Q e f x y) (s : Plus Q e f x y o) :=
    phase_skew h vA phase sep a s
  obtain ⟨_,ai,ij,z⟩ := phase
  have center : ScalarCentre Q e f i := by
    intro x y ix
    have ops := Seed.moves p.incidence p.moves
    have rx := (product_axes ix).2
    obtain ⟨_,ax⟩ := adjoint_exists p rx
    obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx ax.1
    obtain ⟨_,two⟩ := ops.sum_exists p.origin rx rx
    obtain ⟨_,_,v,s,t⟩ := skew_split p ax tr two
    obtain ⟨_,tx⟩ := p.product tr.1 ai.radial
    have left := trace_centre p m ax tr tx
    obtain ⟨_,ix',xi⟩ := skew_halve p ai.radial two (skew_sum p t ⟨_,left,tx⟩ (comm v s))
    exact p.incidence.rays.single ix' ix ▸ xi
  exact fun {_ _ _} k => centre_abelian p m ai (phase_distinct p h.anchor ai ij z) center k

theorem frame_iff : TriangleFrame A Q e o i ↔ Abelian Q e f ∧ AxialPhase Q e f o i := by
  constructor
  · rintro ⟨r,ri,eq,sep⟩
    have ph := (equilateral_iff h vA ri).mp eq
    exact ⟨fun t => triangle_abelian h vA r ph sep t,ph⟩
  rintro ⟨c,ph⟩
  have s : SeparateOpposites A Q e i := resolves_opposites h vA (three_distinguish h vA c ph)
  have ri : Radial Q e i := by
    obtain ⟨_,ai,_⟩ := ph
    exact ai.radial
  exact ⟨(unit_reciprocity h vA).mpr ((symmetric_iff h vA).mpr (fun _ _ _ k => c k)),
    ri,(equilateral_iff h vA ri).mpr ph,s⟩

theorem frame_resolves : TriangleFrame A Q e o i ↔
    UnitReciprocity A Q e ∧ Radial Q e i ∧ EquilateralAt A e o i ∧ ResolvesRay A Q e o i := by
  refine ⟨fun g => ⟨g.1,g.2.1,g.2.2.1,?_⟩,fun g =>
    ⟨g.1,g.2.1,g.2.2.1,resolves_opposites h vA g.2.2.2⟩⟩
  obtain ⟨c,ph⟩ := (frame_iff h vA).mp g
  exact three_distinguish h vA c ph

theorem frame_phase : TriangleFrame A Q e o i ↔ PhaseTests Q e f o ∧ TablePhase A i := by
  have p := h.spine
  refine (frame_iff h vA).trans ?_
  constructor
  · rintro ⟨c,ph⟩
    have gen := phase_generator p h.anchor ph
    have tests : PhaseTests Q e f o := phase_tests_iff.mpr
      ⟨⟨plane_tests h,(dilation_abelian p h.anchor).mpr c⟩,i,gen⟩
    exact ⟨tests,(table_generator h vA tests.2.1 i).mpr gen⟩
  rintro ⟨g,t⟩
  exact ⟨(dilation_abelian p h.anchor).mp (phase_tests_iff.mp g).1.2,
    (phase_image_iff p h.anchor).mp ((table_phase_image h vA i).mp t)⟩

theorem frames_iff : (∃ i, TriangleFrame A Q e o i) ↔ PhaseTests Q e f o := by
  refine ⟨fun ⟨_,r⟩ => ((frame_phase h vA).mp r).1,fun g => ?_⟩
  obtain ⟨i,_,k,_⟩ := g.2.2
  exact ⟨i,(frame_phase h vA).mpr ⟨g,(table_phase_image h vA i).mpr k⟩⟩

#print axioms TriangleFrame
#print axioms triangle_abelian
#print axioms frame_iff
#print axioms frame_resolves
#print axioms frame_phase
#print axioms frames_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
