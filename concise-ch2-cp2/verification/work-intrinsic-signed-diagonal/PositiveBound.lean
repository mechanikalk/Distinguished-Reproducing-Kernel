import PositiveOpposite

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

theorem positive_below_add (p : Spine Q e f o) (anc : Anchor Q e)
    (ax : NormBelow Q e f a x) (byy : NormBelow Q e f b y)
    (ab : Plus Q e f a b c) (xy : Plus Q e f x y z) : NormBelow Q e f c z := by
  obtain ⟨_,sa,xa⟩ := ax
  obtain ⟨_,sb,yb⟩ := byy
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (norm_square_fixed p sa).1 (norm_square_fixed p sb).1
  exact ⟨_,square_sum p anc sa sb s,p.plus_medial ab s xa yb xy⟩

/-- The two skew samples each contribute at least the target diagonal.
    The unit pair contributes its square, which also suffices for two. -/
theorem positive_bound {g q n : X} (p : Spine Q e f o) (anc : Anchor Q e)
    (comm : Abelian Q e f) (two : Plus Q e f e e t)
    (four : Plus Q e f t t l) (eight : Plus Q e f l l d)
    (sc : SquareValue Q e f c) (da : NormBelow Q e f d a)
    (ct : Times Q e f c t x) (tx : Plus Q e f t x z)
    (dd : Times Q e f d d q) (cq : Times Q e f c q g)
    (aa : Plus Q e f a a b) (bg : Plus Q e f b g h)
    (zd : Times Q e f z d n) : NormBelow Q e f n h := by
  have central : NormsCentral Q e f := unit_central comm
  have st := square_sum p anc (unit_square p) (unit_square p) two
  have sl := square_sum p anc st st four
  have sd := square_sum p anc sl sl eight
  have td := norm_trans p anc (show NormBelow Q e f t l from ⟨_,st,four⟩) ⟨_,sl,eight⟩
  obtain ⟨_,dt⟩ := p.product eight.1 two.1
  obtain ⟨_,cdt⟩ := p.product (product_axes ct).1 (product_axis dt)
  have left := positive_below_add p anc da da
    (p.left_dist two (p.unit_right eight.1) (p.unit_right eight.1) dt) aa
  have right := norm_mul p central sc cdt cq (norm_mul p central sd dt dd td)
  exact positive_below_add p anc left right
    (p.right_dist tx (comm dt) (p.associate ct (comm dt) cdt) zd) bg

#print axioms positive_below_add
#print axioms positive_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
