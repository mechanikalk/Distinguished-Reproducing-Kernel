import NativeCodeCommon
import NativeCodeCompleteness

/-! Match the two coordinates of a finite point by common fraction
expressions. Both projections cover all finite drawings. Agreement
of outputs is equality of incidence rows on the entire target plane. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Difference Opposite Conjugate Pairing)
open PencilMoves (zero_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w u v : X} {a b c p q r s l t : Y}

/-- Match both coordinates without choosing representatives of rows. -/
def CommonPoint (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop)
    (a b c : Y) (x : X) (p : Y) :=
  ∃ u v r s, Grid Q e f u v x ∧ Grid R a b r s p ∧
    Common Q e f i R a b c u r ∧ Common Q e f i R a b c v s

theorem CommonPoint.flip (g : CommonPoint Q e f i R a b c x p) :
    CommonPoint R a b c Q e f i p x := by
  obtain ⟨_,_,_,_,gx,gp,m,n⟩ := g
  exact ⟨_,_,_,_,gp,gx,m.flip,n.flip⟩

theorem CommonPoint.drawn (g : CommonPoint Q e f i R a b c x p)
    (h : Three Q e f i) : DrawnPoint Q e f i x := by
  obtain ⟨_,_,_,_,gx,_,m,n⟩ := g
  exact ⟨_,_,gx,m.drawn h,n.drawn h⟩

theorem Form.At.star {A : Form} (g : A.At Q e f i x) (h : Three Q e f i)
    (cx : Conjugate Q e f x y) : Form.At ⟨A.re,A.im.opposite⟩ Q e f i y := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ha,hb,ib,add⟩ := g
  have ir := term_axis h (t:=.imag) rfl
  have br := h.real_axis hb.real
  obtain ⟨_,op⟩ := m.solve ho br (zero_axis ho)
  obtain ⟨_,prod⟩ := m.product_exists r t ir ((m.vertical ho).mpr op).axes.2.1
  have neg := m.left_dist r t h.no_box op ib prod (CodeDraw.times_zero h ir ho)
  obtain ⟨_,sq⟩ := m.product_exists r t br br
  obtain ⟨_,cc,⟨_,hz,opp⟩,_⟩ := h.imag_term (h.real_conj hb.real) ib sq
  have eq := m.cancel ho ((m.zero_unique hz ho) ▸ opp) neg
  exact ⟨_,_,_,ha,hb.neg h ⟨_,ho,op⟩,prod,
    (m.conj_plus r (h.real_conj ha.real) (eq ▸ cc) cx).mp add⟩

variable (h : Three Q e f i) (k : Three R a b c)
include h k

theorem Common.star (g : Common Q e f i R a b c x p)
    (cx : Conjugate Q e f x y) (cp : Conjugate R a b p q) :
    Common Q e f i R a b c y q := by
  obtain ⟨_,dx,dp⟩ := g
  exact ⟨_,dx.star h cx,dp.star k cp⟩

theorem Common.neg_unit (g : Common Q e f i R a b c x p) :
    Opposite Q e f e x ↔ Opposite R a b a p := by
  constructor
  · rintro ⟨_,ho,add⟩
    obtain ⟨_,hj⟩ := k.ground.2.reflection.origin
    exact ⟨_,hj,(Common.unit h k).sum_image h k g (Common.zero h k ho hj) add⟩
  · rintro ⟨_,ho,add⟩
    obtain ⟨_,hj⟩ := h.ground.2.reflection.origin
    exact ⟨_,hj,(Common.unit k h).sum_image k h g.flip (Common.zero k h ho hj) add⟩

namespace CommonPoint

theorem total (dx : DrawnPoint Q e f i x) : ∃ p, CommonPoint Q e f i R a b c x p := by
  obtain ⟨_,_,gx,du,dv⟩ := dx
  obtain ⟨_,m⟩ := Common.total h k du
  obtain ⟨_,n⟩ := Common.total h k dv
  obtain ⟨_,gp⟩ := k.ground.2.moves.make _ _ m.flip.axis n.flip.axis
  exact ⟨_,_,_,_,_,gx,gp,m,n⟩

theorem onto (dp : DrawnPoint R a b c p) : ∃ x, CommonPoint Q e f i R a b c x p := by
  obtain ⟨_,g⟩ := total k h dp
  exact ⟨_,g.flip⟩

theorem rows (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) : SameRow Q x y ↔ SameRow R p q := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,n,s,u,_⟩ := k.ground
  obtain ⟨_,_,_,_,xx,pp,one,two⟩ := gx
  obtain ⟨_,_,_,_,yy,qq,three,four⟩ := gy
  exact (m.row_labels r t h.no_box xx yy).trans
    ((and_congr (one.eq three h k) (two.eq four h k)).trans
      (n.row_labels s u k.no_box pp qq).symm)

theorem unique (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c x q) : SameRow R p q :=
  (gx.rows h k gy).mp (fun _ => Iff.rfl)

theorem pair (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (u : Pairing Q e f x y z)
    (v : Pairing R a b p q l) : Common Q e f i R a b c z l := by
  obtain ⟨_,m,r,_,_⟩ := h.ground
  obtain ⟨_,n,s,_,_⟩ := k.ground
  obtain ⟨_,_,_,_,xx,pp,A,B⟩ := gx
  obtain ⟨_,_,_,_,yy,qq,C,D⟩ := gy
  obtain ⟨_,_,_,_,_,_,_,_,xx',yy',g,j,ac,bd,add⟩ := u
  obtain ⟨_,_,_,_,_,_,_,_,pp',qq',g',j',ac',bd',add'⟩ := v
  obtain ⟨rfl,rfl⟩ := m.point_labels r xx xx'
  obtain ⟨rfl,rfl⟩ := m.point_labels r yy yy'
  obtain ⟨rfl,rfl⟩ := n.point_labels s pp pp'
  obtain ⟨rfl,rfl⟩ := n.point_labels s qq qq'
  exact (A.times h k (C.star h k g g') ac ac').plus h k
    (B.times h k (D.star h k j j') bd bd') add add'

theorem map_pair (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (u : Pairing Q e f x y z)
    (v : Common Q e f i R a b c z l) : Pairing R a b p q l := by
  obtain ⟨_,m,r,t,_⟩ := k.ground
  obtain ⟨_,pairing⟩ := m.pairing_exists r t p q
  exact ((gx.pair h k gy u pairing).eq v h k).mp rfl ▸ pairing

theorem incident (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) : Q x y ↔ R p q := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,n,s,u,_⟩ := k.ground
  obtain ⟨_,left⟩ := m.pairing_exists r t x y
  obtain ⟨_,right⟩ := n.pairing_exists s u p q
  exact (h.edge_pairing left).trans
    (((gx.pair h k gy left right).neg_unit h k).trans (k.edge_pairing right).symm)

#print axioms CommonPoint
#print axioms flip
#print axioms drawn
#print axioms Form.At.star
#print axioms Common.star
#print axioms Common.neg_unit
#print axioms total
#print axioms onto
#print axioms rows
#print axioms unique
#print axioms pair
#print axioms map_pair
#print axioms incident
end CommonPoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile
