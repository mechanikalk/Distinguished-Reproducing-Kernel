import NativeSeedOrbitShift

/-! The radial neighbour operation is involutive, so two shifts add.
On a point of norm one, its neighbour is its negative. Scaling one
endpoint of an edge by a positive mark and the other by its inverse
preserves incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral Conjugate)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i a b d w x y : X} {n : Nat}

theorem preserve_edge (h : Three Q e f i) (ra : Radial Q e a) (rb : Radial Q e b)
    (edge : Q a b) (hd : PositiveMark Q e f d) (inv : Inverse Q e f d w)
    (ax : Times Q e f a w x) (by' : Times Q e f b d y) : Q x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,cb⟩ := p.conjugate_exists r rb
  obtain ⟨_,cy⟩ := p.conjugate_exists r (product_axis by')
  have both := (p.conj_times r cb (h.mark_conj hd) cy).mp by'
  obtain ⟨_,prod,neg⟩ := (cb.2.2 a ra).mp edge
  obtain ⟨_,xy⟩ := p.product_exists r t (product_axis ax) cy.2.1
  have test := h.clear_product ax both (h.drawing_comm inv) prod xy
  have eq := (p.full_rays r t).single test (p.times_one r (product_axis prod))
  exact (cy.2.2 _ (product_axis ax)).mpr ⟨_,eq ▸ xy,neg⟩

namespace Machine
variable (m : Machine Q e f i) (o : Named Q e f i)

def mate (a : Named Q e f i) := m.B o a

def add (a b : Named Q e f i) := m.B a (m.mate o b)

def multiple (a : Named Q e f i) (n : Nat) : Named Q e f i :=
  Nat.rec o (fun _ p => m.add o p a) n

variable (h : Three Q e f i) (ho : Origin Q o.point)
include h ho

theorem mate_ok (a : Named Q e f i) : Mate Q e a.point (m.mate o a).point := by
  obtain ⟨_,v,s⟩ := m.valid o a
  have p := h.ground.2.moves
  have eq := p.single ho (p.commute ho (p.plus_zero v.2.1 ho))
    ((projective_plus h _ _ _).mp s)
  exact eq ▸ v

theorem add_ok (a b : Named Q e f i) : Plus Q e f a.point b.point (m.add o a b).point := by
  obtain ⟨_,v,s⟩ := m.valid a (m.mate o b)
  obtain rfl := v.unique h ((m.mate_ok o h ho b).reverse h)
  exact (projective_plus h _ _ _).mp s

theorem multiple_ok (a : Named Q e f i) (g : Numeral Q e f n x) :
    Times Q e f a.point x (m.multiple o a n).point := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  refine Nat.rec (motive := fun n => ∀ x, Numeral Q e f n x →
    Times Q e f a.point x (m.multiple o a n).point) ?_ ?_ n x g
  · intro x hx
    obtain rfl := p.zero_unique hx ho
    exact CodeDraw.times_zero h (a.axis h) ho
  · rintro j ih x ⟨y,gy,s⟩
    obtain ⟨_,z⟩ := p.product_exists r t (a.axis h) s.1
    have v := p.left_dist r t h.no_box s (ih y gy) (p.times_one r (a.axis h)) z
    exact p.single ho v (m.add_ok o h ho (m.multiple o a j) a) ▸ z

theorem unit_mate (a : Named Q e f i) (ha : NormGraph Q e f a.point e) :
    Q a.point (m.mate o a).point ∧ Opposite Q e f a.point (m.mate o a).point := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ca,norm⟩ := ha
  obtain ⟨z,s⟩ := p.solve ho ca.1 (zero_axis ho)
  have rz := ((p.vertical ho).mpr s).axes.2.1
  obtain ⟨_,prod⟩ := p.product_exists r t ca.2.1 rz
  have sum := p.left_dist r t h.no_box s norm prod (CodeDraw.times_zero h ca.2.1 ho)
  have hit : Q a.point z :=
    (h.symmetric _ _).mpr ((ca.2.2 _ rz).mpr ⟨_,h.drawing_comm prod,_,ho,sum⟩)
  have eq := (m.mate_ok o h ho a).unique h ⟨a.axis h,rz,.inr hit⟩
  exact ⟨eq.symm ▸ hit,_,ho,eq.symm ▸ s⟩

theorem scaled (a b : Named Q e f i) (edge : Q a.point b.point)
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) :
    Times Q e f a.point w (m.mate o (m.multiple o b n.succ)).point := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,g,_⟩ := id inv
  obtain ⟨_,ax⟩ := p.product_exists r t (a.axis h) g.2.1
  have bd := m.multiple_ok o h ho b hd
  have hit := preserve_edge h (a.axis h) (b.axis h) edge ⟨n,hd⟩ inv ax bd
  have eq := (m.mate_ok o h ho (m.multiple o b n.succ)).unique h
    ⟨product_axis bd,product_axis ax,.inr ((h.symmetric _ _).mp hit)⟩
  exact eq.symm ▸ ax

#print axioms mate
#print axioms add
#print axioms multiple
#print axioms mate_ok
#print axioms add_ok
#print axioms multiple_ok
#print axioms unit_mate
#print axioms scaled
end Machine
#print axioms preserve_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
