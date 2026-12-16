import RankPlane
import RankLoop

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- This is an output property. Both the skew direction i and its
   weight w are found inside the table. -/
def PlaneAt (Q : X → X → Prop) (e f o i w : X) :=
  (∃ j, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ ¬ Origin Q i ∧ Times Q e f i j w) ∧
  Adjoint Q e f w w ∧ ¬ Origin Q w ∧
  (∀ x, ∃ a b c d, FourReadings Q e f i x a b c d) ∧
  (∀ a b c d, (∃ x, FourReadings Q e f i x a b c d) ↔
    Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ Adjoint Q e f c c ∧ Adjoint Q e f d d) ∧
  (∀ x y a b c d l₁ l₂ a₁ a₂, FourReadings Q e f i x a b c d →
    FourReadings Q e f i y l₁ l₂ a₁ a₂ →
    (SameRow Q x y ↔ a=l₁ ∧ b=l₂ ∧ c=a₁ ∧ d=a₂)) ∧
  ∀ x a b, Cartesian Q e f i x a b →
    ∃ aa bb v z y, Times Q e f a a aa ∧ Times Q e f b b bb ∧ Times Q e f w bb v ∧
      Plus Q e f aa v z ∧ Adjoint Q e f x y ∧ Times Q e f x y z ∧ (z=o ↔ x=o)

theorem make_plane (p : Spine Q e f o) (m : Abelian Q e f)
    (ij : Adjoint Q e f i j) (s : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (weight : Times Q e f i j w) : PlaneAt Q e f o i w := by
  obtain ⟨all,onto,unique⟩ := rows p m ij s ni
  exact ⟨⟨j,ij,s,ni,weight⟩,ij.product p (ij.reverse p) weight weight,
    p.product_nonzero ni (ij.live p ni) weight,all,onto,unique,
    fun _ _ _ => norm_formula p m ij s weight⟩

theorem asymmetric_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ x y, F x y ≠ F y x) ↔ ∃ i w, PlaneAt (Links (Entries F)) e f o i w := by
  have d := r.source.diagonal.tests
  have p := r.spine
  apply (cell_iff F r).trans
  constructor
  · rintro ⟨_,_,h,ne⟩
    obtain ⟨_,i,j,_,ij,s,ni,_⟩ := direction_of_pair p h ne
    obtain ⟨w,n⟩ := p.product ij.radial ij.1
    exact ⟨i,w,make_plane p (fun {_ _ _} t => dilation_order p d.1.geometry.anchor d.2 t)
      ij s ni n⟩
  rintro ⟨_,_,⟨_,ij,s,ni,_⟩,_⟩
  exact ⟨_,_,ij,skew_distinct p ij s ni⟩

theorem square_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : PlaneAt (Links (Entries F)) e f o i w) :
    (∃ x, F (F x e) (F e x) = o) ↔
      ∃ b, Adjoint (Links (Entries F)) e f b b ∧ Times (Links (Entries F)) e f b b w := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have m : Abelian (Links (Entries F)) e f := fun {_ _ _} t => dilation_order p anc d.2 t
  obtain ⟨_,ij,s,ni,n⟩ := h.1
  apply (centre_loop F r).symm.trans
  apply Iff.trans _ (normalizable p m ij s ni n)
  constructor
  · intro roots
    obtain ⟨_,j,g⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp roots)
    exact ⟨j,generator_phase p anc m g⟩
  rintro ⟨j,g⟩
  exact (centre_roots_iff r.source).mpr (phase_tests_iff.mpr ⟨d,j,phase_generator p anc g⟩)

theorem unit_plane (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (loop : F (F x y) (F y x) = o) :
    PlaneAt (Links (Entries F)) e f o (F x y) e := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have m : Abelian (Links (Entries F)) e f := fun {_ _ _} t => dilation_order p anc d.2 t
  obtain ⟨_,ij,unit,s⟩ := generator_phase p anc m ((loop_iff F r x y).mp loop)
  exact make_plane p m ij s (fun z => (generator_edge d).mp ((loop_iff F r x y).mp loop) |>.elim (fun a h => z a h.2)) unit

#print axioms PlaneAt
#print axioms make_plane
#print axioms asymmetric_iff
#print axioms square_iff
#print axioms unit_plane
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
