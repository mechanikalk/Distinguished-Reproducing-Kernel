import NativeGenerationShape

/-! Expand the two symmetric products before adding the cubes.
This yields a central second difference linear in the centre point.
The coefficient is obtained by squaring, tripling and doubling. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y a b c d u v k j t s w z l : X}
variable {F D G : X → X → Prop}

def CubeSlope (Q : X → X → Prop) (e f y l : X) :=
  ∃ q d s, Times Q e f y y q ∧ Plus Q e f q q d ∧ Plus Q e f q d s ∧ Plus Q e f s s l

variable (p : ReciprocalPanel Q e f i)
include p

theorem symmetric_products {A B C H M N R L : X}
    (xy : Plus Q e f x y u) (vy : Plus Q e f v y x)
    (ab : Plus Q e f a b j) (kb : Plus Q e f k b a)
    (xa : Times Q e f x a A) (yb : Times Q e f y b B)
    (xb : Times Q e f x b C) (ya : Times Q e f y a H)
    (even : Plus Q e f A B M) (odd : Plus Q e f C H N)
    (uj : Times Q e f u j R) (vk : Times Q e f v k L) :
    Plus Q e f M N R ∧ Plus Q e f L N M := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have ry := ((m.vertical ho).mpr xy).axes.2.1
  constructor
  · obtain ⟨_,xj⟩ := m.product_exists r t vy.1 ab.1
    obtain ⟨_,yj⟩ := m.product_exists r t ry ab.1
    exact Direction.Interpolation.crossed p (m.left_dist r t hb ab xa xb xj)
      (m.commute ho (m.left_dist r t hb ab ya yb yj)) even odd (m.right_dist r t hb xy xj yj uj)
  · have rk := ((m.vertical ho).mpr kb).axes.1
    obtain ⟨_,xk⟩ := m.product_exists r t vy.1 rk
    obtain ⟨_,yk⟩ := m.product_exists r t ry rk
    obtain ⟨_,mid⟩ := m.sum_exists ho (product_axis yk) (product_axis xb)
    have first := m.regroup r t hb (m.right_dist r t hb vy vk yk xk) mid
      (m.left_dist r t hb kb xk xb xa)
    have last := m.regroup r t hb (m.commute ho (m.left_dist r t hb kb yk yb ya)) mid
      (m.commute ho odd)
    exact m.regroup r t hb first (m.commute ho last) even

theorem cube_slope (ry : Radial Q e y) : ∃ l, CubeSlope Q e f y l := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,sq⟩ := m.product_exists r t ry ry
  obtain ⟨_,dbl⟩ := m.sum_exists ho (product_axis sq) (product_axis sq)
  obtain ⟨_,tri⟩ := m.sum_exists ho (product_axis sq) dbl.1
  obtain ⟨_,last⟩ := m.sum_exists ho tri.1 tri.1
  exact ⟨_,_,_,_,sq,dbl,tri,last⟩

theorem cube_bend (slope : CubeSlope Q e f y l) (g : Bend Q e (Cube Q e) x y z) :
    Times Q e f l x z := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨q,d,s,sq,dbl,tri,last⟩ := slope
  obtain ⟨u,v,a,b,c,h,w,add,sub,⟨_,uu,ua⟩,⟨_,vv,vb⟩,⟨_,xx,xc⟩,aw,ch,hz⟩ := g
  have up := (p.plus_iff _ _ _).mp add
  have down := (p.plus_iff _ _ _).mp sub
  have rx := add.1
  have ry := add.2.1
  obtain ⟨_,xy⟩ := m.product_exists r t rx ry
  obtain ⟨_,even⟩ := m.sum_exists ho xx.2.2.1 (product_axis sq)
  obtain ⟨_,odd⟩ := m.sum_exists ho (product_axis xy) (product_axis xy)
  have squares := symmetric_products p up down up down ((p.times_iff _ _ _).mp xx) sq
    xy (p.drawing_comm xy) even odd ((p.times_iff _ _ _).mp uu) ((p.times_iff _ _ _).mp vv)
  obtain ⟨_,xE⟩ := m.product_exists r t rx even.1
  obtain ⟨_,yO⟩ := m.product_exists r t ry odd.1
  obtain ⟨_,xO⟩ := m.product_exists r t rx odd.1
  obtain ⟨_,yE⟩ := m.product_exists r t ry even.1
  obtain ⟨_,E⟩ := m.sum_exists ho (product_axis xE) (product_axis yO)
  obtain ⟨_,O⟩ := m.sum_exists ho (product_axis xO) (product_axis yE)
  have cubes := symmetric_products p up down squares.1 squares.2 xE yO xO yE E O
    (p.drawing_comm ((p.times_iff _ _ _).mp ua)) (p.drawing_comm ((p.times_iff _ _ _).mp vb))
  have total := m.regroup r t hb cubes.1 (m.commute ho cubes.2) ((p.plus_iff _ _ _).mp aw)
  obtain ⟨_,xq⟩ := m.product_exists r t rx (product_axis sq)
  obtain ⟨_,xyy⟩ := m.product_exists r t (product_axis xy) ry
  obtain rfl := m.mul_assoc r t hb xy sq xyy xq
  have xpart := m.left_dist r t hb even (p.drawing_comm ((p.times_iff _ _ _).mp xc)) xq xE
  have ypart := m.right_dist r t hb odd xyy xyy (p.drawing_comm yO)
  obtain ⟨_,xd⟩ := m.product_exists r t rx dbl.1
  obtain rfl := m.single ho (m.left_dist r t hb dbl xq xq xd) ypart
  obtain ⟨_,xs⟩ := m.product_exists r t rx tri.1
  obtain ⟨_,xl⟩ := m.product_exists r t rx last.1
  have middle := m.regroup r t hb xpart (m.left_dist r t hb tri xq xd xs) E
  have out := Direction.Interpolation.crossed p middle middle ((p.plus_iff _ _ _).mp ch)
    (m.left_dist r t hb last xs xs xl) total
  exact m.cancel ho out ((p.plus_iff _ _ _).mp hz) ▸ p.drawing_comm xl

#print axioms CubeSlope
#print axioms symmetric_products
#print axioms cube_slope
#print axioms cube_bend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
