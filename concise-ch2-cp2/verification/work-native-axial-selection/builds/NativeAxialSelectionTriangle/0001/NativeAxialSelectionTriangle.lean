import NativeAxialSelectionTurns
import NativeAxialSelectionReciprocity

/-! Recognize the two orientations from one equilateral triangle and an exclusion of competitors. The second vertex is produced by taking the opposite. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def PhaseTests (Q : X → X → Prop) (e f o : X) :=
  PlaneTests Q e f o ∧ RadialProbe Q e ∧ TwoPhases Q e

def TriangleTest (A : X → X → X → Prop) (Q : X → X → Prop) (e o : X) :=
  (∃ i, Radial Q e i ∧ EquilateralAt A e o i) ∧
    ∀ x y, Radial Q e x → Radial Q e y → EquilateralAt A e o x →
      EquilateralAt A e o y → x≠y → HalfTurn Q x y

theorem phase_tests_iff :
    PhaseTests Q e f o ↔ DualTests Q e f o ∧ ∃ i, Generator Q e i := by
  constructor
  · rintro ⟨g,s,t⟩
    have p := g.geometry.spine
    have a := g.geometry.anchor
    obtain ⟨c,v⟩ := (phases_iff p a).mp ⟨s,t⟩
    exact ⟨⟨g,(dilation_abelian p a).mpr c⟩,v⟩
  rintro ⟨⟨g,t⟩,v⟩
  have p := g.geometry.spine
  have a := g.geometry.anchor
  exact ⟨g,(phases_iff p a).mpr ⟨(dilation_abelian p a).mp t,v⟩⟩

theorem phase_tests_generator (g : PhaseTests Q e f o) :
    Generator Q e x ↔ PhaseImage Q e x := by
  have h := g.1.geometry
  exact Iff.trans ⟨generator_phase h.spine h.anchor (fun m => phase_forces h.spine h.anchor g.2.1 g.2.2 m),
    phase_generator h.spine h.anchor⟩ (phase_image_iff h.spine h.anchor).symm

theorem triangle_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    TriangleTest A Q e o ↔ TwoPhases Q e := by
  have p := h.spine
  have w (x : X) := phase_reading (x:=x) h vA
  have eq (x : X) := phase_image_iff (x:=x) p h.anchor
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨⟨i,r,u⟩,test⟩
    have pi := (w i).mpr ⟨r,u⟩
    obtain ⟨j,a,m,t⟩ := (eq i).mp pi
    refine ⟨i,j,pi,(eq j).mpr (phase_reverse p a m t),phase_distinct p h.anchor a m t,?_⟩
    intro x d
    obtain ⟨rx,k⟩ := (w x).mp d
    rcases axis_split p r rx with same|ne
    · exact .inl same.symm
    exact .inr (ops.cancel p.origin (half_plus p r (test _ _ r rx u k ne)) t)
  rintro ⟨i,j,pi,pj,ne,only⟩
  obtain ⟨k,a,m,t⟩ := (eq i).mp pi
  have ki := phase_distinct p h.anchor a m t
  have kj := (only k ((eq k).mpr (phase_reverse p a m t))).resolve_left (Ne.symm ki)
  subst k
  refine ⟨⟨i,(w i).mp pi⟩,?_⟩
  intro x y rx ry v u n
  rcases only x ((w x).mpr ⟨rx,v⟩) with rfl|rfl <;>
    rcases only y ((w y).mpr ⟨ry,u⟩) with rfl|rfl
  · exact (n rfl).elim
  · exact half_of_sum p t
  · exact half_of_sum p (ops.commute p.origin t)
  exact (n rfl).elim

#print axioms PhaseTests
#print axioms TriangleTest
#print axioms phase_tests_iff
#print axioms phase_tests_generator
#print axioms triangle_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
