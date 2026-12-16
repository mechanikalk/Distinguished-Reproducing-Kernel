import RankCell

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' q t' u' v' w' : Y}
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


/- The direction i need not have unit length. Its conjugate is j = −i. -/
variable (p : Spine Q e f o)
include p

theorem direction_of_pair (h : Adjoint Q e f x y) (ne : x≠y) :
    ∃ a i j, Adjoint Q e f a a ∧ Adjoint Q e f i j ∧ Plus Q e f i j o ∧
      ¬ Origin Q i ∧ Plus Q e f a i x ∧ Plus Q e f a j y := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,t⟩ := trace_exists p h.radial
  have ha := t.fixed p
  obtain ⟨i,j,ij,s,ai⟩ := t.remainder p
  obtain ⟨_,aj⟩ := ops.sum_exists p.origin ha.1 ij.1
  have ay := adjoint_unique p (ha.add p ij ai aj) h
  refine ⟨a,i,j,ha,ij,s,?_,ai,ay ▸ aj⟩
  intro z
  have ax := ops.single p.origin ai (ops.plus_zero ha.1 z)
  exact ne (ax.trans (adjoint_unique p ha (ax ▸ h)))

theorem skew_division (m : Abelian Q e f)
    (ij : Adjoint Q e f i j) (s : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (uv : Adjoint Q e f u v) (t : Plus Q e f u v o) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f i b u := by
  obtain ⟨b,rb,bi,_⟩ := p.divide_right ij.radial ni uv.radial
  obtain ⟨_,ab⟩ := adjoint_exists p rb
  obtain ⟨_,cj⟩ := p.product ab.1 ij.1
  obtain ⟨_,bj⟩ := p.product rb ij.1
  have eq := adjoint_unique p (ab.product p ij bi (m cj)) uv
  have neg := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist s bi bj (p.times_zero_right rb)) t
  have same := p.cancel_right (ij.live p ni) (eq ▸ cj) (neg ▸ bj)
  exact ⟨b,same ▸ ab,m bi⟩

theorem coordinates (m : Abelian Q e f)
    (ij : Adjoint Q e f i j) (s : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (rx : Radial Q e x) : ∃ a b, Cartesian Q e f i x a b := by
  obtain ⟨a,t⟩ := trace_exists p rx
  obtain ⟨_,_,uv,h,au⟩ := t.remainder p
  obtain ⟨b,hb,ib⟩ := skew_division p m ij s ni uv h
  exact ⟨a,b,t.fixed p,hb,_,ib,au⟩

theorem first_coordinate (m : Abelian Q e f)
    (ij : Adjoint Q e f i j) (s : Plus Q e f i j o)
    (g : Cartesian Q e f i x a b) : HalfTrace Q e f x a := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ib,au⟩ := g.value
  obtain ⟨_,jb⟩ := p.product ij.1 g.imagPart.1
  obtain ⟨_,av⟩ := ops.sum_exists p.origin g.realPart.1 (product_axis jb)
  obtain ⟨_,aa⟩ := ops.sum_exists p.origin g.realPart.1 g.realPart.1
  have v := g.realPart.add p (ij.product p g.imagPart ib (m jb)) au av
  have z := p.right_dist s ib jb (p.times_zero_left g.imagPart.1)
  exact ⟨_,_,v,p.plus_medial au av aa z (ops.plus_zero aa.1 p.origin),aa⟩

theorem unique_coordinates (m : Abelian Q e f)
    (ij : Adjoint Q e f i j) (s : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (g : Cartesian Q e f i x a b) (h : Cartesian Q e f i x u v) : a=u ∧ b=v := by
  obtain rfl := (first_coordinate p m ij s g).unique p (first_coordinate p m ij s h)
  obtain ⟨_,ib,ab⟩ := g.value
  obtain ⟨_,iv,av⟩ := h.value
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin ab av
  exact ⟨rfl,p.cancel_right ni (m ib) (m iv)⟩

theorem skew_distinct (_ij : Adjoint Q e f i j) (s : Plus Q e f i j o)
    (ni : ¬ Origin Q i) : i≠j := by
  intro h
  exact ni (p.double_zero ⟨o,p.origin,h.symm ▸ s⟩)

#print axioms direction_of_pair
#print axioms skew_division
#print axioms coordinates
#print axioms first_coordinate
#print axioms unique_coordinates
#print axioms skew_distinct
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
