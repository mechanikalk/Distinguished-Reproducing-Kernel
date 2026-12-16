import RankWeight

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


variable (p : Spine Q e f o) (m : Abelian Q e f)
include p m

/- Four fixed coordinates for the original rows, before normalization. -/
theorem rows (ij : Adjoint Q e f i j) (s : Plus Q e f i j o) (ni : ¬ Origin Q i) :
    (∀ x, ∃ a b c d, FourReadings Q e f i x a b c d) ∧
    (∀ a b c d, (∃ x, FourReadings Q e f i x a b c d) ↔
      Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ Adjoint Q e f c c ∧ Adjoint Q e f d d) ∧
    ∀ x y a b c d l₁ l₂ a₁ a₂, FourReadings Q e f i x a b c d →
      FourReadings Q e f i y l₁ l₂ a₁ a₂ →
      (SameRow Q x y ↔ a=l₁ ∧ b=l₂ ∧ c=a₁ ∧ d=a₂) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,ab⟩ := coordinates p m ij s ni gx.1
    obtain ⟨_,_,cd⟩ := coordinates p m ij s ni gx.2.1
    exact ⟨_,_,_,_,_,_,gx,ab,cd⟩
  · intro a b c d
    constructor
    · rintro ⟨_,_,_,_,ab,cd⟩
      exact ⟨ab.realPart,ab.imagPart,cd.realPart,cd.imagPart⟩
    rintro ⟨aa,bb,cc,dd⟩
    obtain ⟨_,ab,_⟩ := cartesian_point p ij.radial aa bb
    obtain ⟨_,cd,_⟩ := cartesian_point p ij.radial cc dd
    obtain ⟨_,gx⟩ := p.incidence.make p.moves ab.radial cd.radial
    exact ⟨_,_,_,gx,ab,cd⟩
  rintro x y a b c d l₁ l₂ a₁ a₂ ⟨_,_,gx,ab,cd⟩ ⟨_,_,gy,ab',cd'⟩
  constructor
  · intro row
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gy row
    obtain ⟨h,k⟩ := unique_coordinates p m ij s ni ab ab'
    exact ⟨h,k,unique_coordinates p m ij s ni cd cd'⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  obtain rfl := Cartesian.single p ab ab'
  obtain rfl := Cartesian.single p cd cd'
  exact p.labels gx gy

/- For a scalar written a + i b, the Hermitian norm is a² + w b²
   with w = i i†. All products are constructed on the recovered axis. -/
theorem norm_formula (ij : Adjoint Q e f i j) (s : Plus Q e f i j o)
    (n : Times Q e f i j w) (g : Cartesian Q e f i x a b) :
    ∃ aa bb v z y, Times Q e f a a aa ∧ Times Q e f b b bb ∧ Times Q e f w bb v ∧
      Plus Q e f aa v z ∧ Adjoint Q e f x y ∧ Times Q e f x y z ∧ (z=o ↔ x=o) := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,aa⟩ := p.product g.realPart.1 g.realPart.1
  obtain ⟨_,bb⟩ := p.product g.imagPart.1 g.imagPart.1
  obtain ⟨_,v⟩ := p.product (product_axis n) (product_axis bb)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin (product_axis aa) (product_axis v)
  obtain ⟨_,ib,au⟩ := g.value
  obtain ⟨_,bj⟩ := p.product g.imagPart.1 ij.1
  have uv := square_combine p (fun _ _ _ k => m k) g.imagPart n bb ib bj v
  have nz := p.right_dist s ib (m bj) (p.times_zero_left g.imagPart.1)
  obtain ⟨_,av⟩ := ops.sum_exists p.origin g.realPart.1 (product_axis bj)
  have star := g.realPart.add p (ij.product p g.imagPart ib bj) au av
  obtain ⟨_,ak⟩ := p.product g.realPart.1 (product_axis ib)
  obtain ⟨_,al⟩ := p.product g.realPart.1 (product_axis bj)
  have cross := p.left_dist nz ak al (p.times_zero_right g.realPart.1)
  obtain ⟨_,xa⟩ := p.product g.radial g.realPart.1
  obtain ⟨_,xv⟩ := p.product g.radial (product_axis bj)
  obtain ⟨_,xy⟩ := p.product g.radial star.1
  have total := p.plus_medial sum cross (p.right_dist au aa (m ak) xa)
    (ops.commute p.origin (p.right_dist au al uv xv)) (p.left_dist av xa xv xy)
  obtain rfl := ops.single p.origin total (ops.plus_zero sum.1 p.origin)
  refine ⟨_,_,_,_,_,aa,bb,v,sum,star,xy,?_⟩
  constructor
  · intro z
    exact p.pin ((p.split g.radial).resolve_right
      (fun nx => p.product_nonzero nx (star.live p nx) xy (z.symm ▸ p.origin)))
  rintro rfl
  exact p.incidence.rays.single xy (p.times_zero_left star.1)

#print axioms rows
#print axioms norm_formula
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
