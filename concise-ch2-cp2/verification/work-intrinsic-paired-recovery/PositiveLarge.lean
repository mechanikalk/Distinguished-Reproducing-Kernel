import PositiveBase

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
open Release RayCycle RowsTurn PolarCode Ordered
open NativeIncidencePlane (Power)

/-- Add the inverse of the adjoint to a nonzero skew label x.
    Its two cross terms both give the unit. The remaining terms
    are the norms of x and of the added inverse. -/
theorem positive_large_skew (p : Spine Q e f o) (anc : Anchor Q e)
    (ad : Adjoint Q e f x y) (sign : Plus Q e f x y o) (nx : ¬ Origin Q x) :
    ∃ i j c l, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
      SquareValue Q e f l ∧ Plus Q e f e l c := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨v,rv,_,yv,vy,_⟩ := p.two_sided_inverse ad.1 (ad.live p nx)
  obtain ⟨w,vw⟩ := adjoint_exists p rv
  have wx := (ad.reverse p).inverse p vw yv
  have xw := vw.inverse p (ad.reverse p) vy
  obtain ⟨_,vx⟩ := p.product rv ad.radial
  obtain ⟨_,s⟩ := op.sum_exists p.origin rv vw.1
  obtain ⟨_,sx⟩ := p.product s.1 ad.radial
  have zero := op.single p.origin (p.right_dist s vx wx sx)
    (p.left_dist sign vx vy (p.times_zero_right rv))
  have opp := p.cancel_right nx (zero ▸ sx) (p.times_zero_left ad.radial)
  obtain ⟨i,xi⟩ := op.sum_exists p.origin ad.radial rv
  obtain ⟨j,yj⟩ := op.sum_exists p.origin ad.1 vw.1
  have skew := p.plus_medial xi yj sign (opp ▸ s)
    (op.plus_zero (zero_axis p.origin) p.origin)
  obtain ⟨_,xy⟩ := p.product ad.radial ad.1
  obtain ⟨_,vw'⟩ := p.product rv vw.1
  obtain ⟨_,xj⟩ := p.product ad.radial yj.1
  obtain ⟨_,vj⟩ := p.product rv yj.1
  obtain ⟨c,ij⟩ := p.product xi.1 yj.1
  have first := p.left_dist yj xy xw xj
  have second := p.left_dist yj vy vw' vj
  have total := op.commute p.origin (p.right_dist xi xj vj ij)
  obtain ⟨l,sum⟩ := op.sum_exists p.origin (product_axis vw') (product_axis xj)
  have large := square_sum p anc ⟨_,_,ad,xy⟩ (unit_square p) first
  exact ⟨i,j,c,l,ad.add p vw xi yj,skew,ij,square_sum p anc ⟨_,_,vw,vw'⟩ large sum,
    add_chain p second sum total⟩

theorem positive_large (r : ReturnsAt K e f o) (asym : ∃ x y u v, K x y u ∧ K y x v ∧ u≠v) :
    ∃ i j c l, Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧
      Times (Links K) e f i j c ∧ SquareValue (Links K) e f l ∧ Plus (Links K) e f e l c := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,_,_,_,xy,yx,ne⟩ := asym
  obtain ⟨_,_,_,_,ad,sign,nx,_⟩ := direction_of_pair p (Cycle.flip r xy yx) ne
  exact positive_large_skew p anc ad sign nx

theorem positive_large_diag (r : ReturnsAt K e f o)
    (ad : Adjoint (Links K) e f i j) (ij : Times (Links K) e f i j c)
    (sl : SquareValue (Links K) e f l) (el : Plus (Links K) e f e l c)
    (ee : K e e d) (ii : K i i a) : NormBelow (Links K) e f d a :=
  (Range.diagonal_order r (r.spine.unit_pair (.inl rfl))
    (line_pair r.spine ad.radial ad ij) ee ii).mpr ⟨l,sl,el⟩

#print axioms positive_large_skew
#print axioms positive_large
#print axioms positive_large_diag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
