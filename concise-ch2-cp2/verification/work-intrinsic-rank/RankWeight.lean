import RankSplit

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

/- The norm of the chosen direction is a fixed scalar. Its class
   modulo nonzero fixed squares is independent of the direction. -/
theorem change_direction (ij : Adjoint Q e f i j)
    (s : Plus Q e f i j o) (ni : ¬ Origin Q i) (n : Times Q e f i j a)
    (uv : Adjoint Q e f u v) (t : Plus Q e f u v o) (nu : ¬ Origin Q u)
    (d : Times Q e f u v b) :
    ∃ x y, Adjoint Q e f x x ∧ ¬ Origin Q x ∧ Times Q e f i x u ∧
      Times Q e f x x y ∧ Times Q e f a y b := by
  obtain ⟨x,h,ix⟩ := skew_division p m ij s ni uv t
  obtain ⟨_,xj⟩ := p.product h.1 ij.1
  obtain rfl := adjoint_unique p (ij.product p h ix xj) uv
  obtain ⟨_,xx⟩ := p.product h.1 h.1
  obtain ⟨_,ay⟩ := p.product (product_axis n) (product_axis xx)
  have eq := p.incidence.rays.single (square_combine p (fun _ _ _ z => m z) h n xx ix xj ay) d
  refine ⟨x,_,h,?_,ix,xx,eq ▸ ay⟩
  intro z
  obtain rfl := p.pin z
  exact nu ((p.incidence.rays.single ix (p.times_zero_right ij.radial)).symm ▸ p.origin)

theorem normalizable (ij : Adjoint Q e f i j)
    (s : Plus Q e f i j o) (ni : ¬ Origin Q i) (n : Times Q e f i j a) :
    (∃ u, AxialPhase Q e f o u) ↔ ∃ x, Adjoint Q e f x x ∧ Times Q e f x x a := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨u,v,h,g,t⟩
    have nu : ¬ Origin Q u := by
      intro z
      obtain rfl := p.pin z
      exact p.unit ((p.incidence.rays.single g (p.times_zero_left h.1)).symm ▸ p.origin)
    obtain ⟨x,_,hx,_,_,xx,ey⟩ := change_direction p m h t nu g ij s ni n
    exact ⟨x,hx,p.incidence.rays.single (p.unit_left (product_axis xx)) ey ▸ xx⟩
  rintro ⟨x,hx,xx⟩
  have na := p.product_nonzero ni (ij.live p ni) n
  have nx : ¬ Origin Q x := by
    intro z
    obtain rfl := p.pin z
    exact na ((p.incidence.rays.single xx (p.times_zero_left (zero_axis p.origin))).symm ▸ p.origin)
  obtain ⟨u,ru,ux,_⟩ := p.divide_right hx.1 nx ij.radial
  obtain ⟨v,h⟩ := adjoint_exists p ru
  obtain ⟨_,xv⟩ := p.product hx.1 h.1
  obtain rfl := adjoint_unique p (h.product p hx ux xv) ij
  obtain ⟨_,uv⟩ := p.product ru h.1
  obtain ⟨_,w⟩ := p.product (product_axis uv) (product_axis xx)
  have eq := p.incidence.rays.single (square_combine p (fun _ _ _ z => m z) hx uv xx ux xv w) n
  have unit := p.cancel_right na (eq ▸ w) (p.unit_left (product_axis xx))
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin ru h.1
  obtain ⟨_,mul⟩ := p.product sum.1 hx.1
  have zero := ops.single p.origin (p.right_dist sum ux (m xv) mul) s
  exact ⟨u,v,h,unit ▸ uv,p.cancel_right nx (zero ▸ mul) (p.times_zero_left hx.1) ▸ sum⟩

#print axioms change_direction
#print axioms normalizable
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
