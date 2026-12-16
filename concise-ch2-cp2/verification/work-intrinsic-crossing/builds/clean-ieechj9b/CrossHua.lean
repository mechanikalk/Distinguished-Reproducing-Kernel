import CrossBase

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

/- For x + y = 1 the polar of the sum of the two mates is xy.
   Distributing over x + y then recovers the square by subtraction. -/
theorem cross_hua (h : Three Q e f i) (sub : Plus Q e f x y e)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (a : Mate Q e x u) (b : Mate Q e y v)
    (sum : Plus Q e f u v w) (c : Mate Q e w t) (sq : Times Q e f x x z) :
    Plus Q e f z t x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have side {l m n d q k : X} (rl : Radial Q e l) (rm : Radial Q e m)
      (hit : Q m n) (star : Conjugate Q e f n d) (lm : Times Q e f l m q)
      (qd : Times Q e f q d k) : Opposite Q e f l k := by
    obtain ⟨_,md,neg⟩ := (star.2.2 _ rm).mp hit
    obtain ⟨_,prod⟩ := p.product_exists r s rl (product_axis md)
    exact p.mul_neg_one r s neg ((p.mul_assoc r s h.no_box lm md qd prod).symm ▸ prod)
  obtain ⟨_,cu⟩ := p.conjugate_exists r a.2.1
  obtain ⟨_,cv⟩ := p.conjugate_exists r b.2.1
  obtain ⟨_,cw⟩ := p.conjugate_exists r c.1
  obtain ⟨_,xy⟩ := p.product_exists r s a.1 b.1
  have rq := product_axis xy
  obtain ⟨_,qu⟩ := p.product_exists r s rq cu.2.1
  obtain ⟨_,qv⟩ := p.product_exists r s rq cv.2.1
  obtain ⟨_,qw⟩ := p.product_exists r s rq cw.2.1
  have oy := side b.1 a.1 (a.2.2.resolve_left (fun hz => nx hz.1)) cu (h.drawing_comm xy) qu
  have ox := side a.1 b.1 (b.2.2.resolve_left (fun hz => ny hz.1)) cv xy qv
  have total := p.left_dist r s h.no_box ((p.conj_plus r cu cv cw).mp sum) qu qv qw
  have neg := p.opposite_sum r s h.no_box (p.commute ho sub) total oy ox
  have hit := (cw.2.2 _ rq).mpr ⟨_,qw,neg⟩
  have eq := c.unique h ⟨c.1,rq,.inr ((h.symmetric _ _).mp hit)⟩
  exact eq.symm ▸ p.left_dist r s h.no_box sub sq xy (p.times_one r a.1)

#print axioms cross_hua
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
