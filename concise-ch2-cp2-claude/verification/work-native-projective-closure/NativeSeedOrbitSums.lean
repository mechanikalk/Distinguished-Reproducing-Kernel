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
variable {Y : Type} (m : Machine Q e i Y)

def mate (a : Y) := m.B m.zero a

def add (a b : Y) := m.B a (m.mate b)

def multiple (a : Y) (n : Nat) : Y :=
  Nat.rec m.zero (fun _ p => m.add p a) n

variable (h : Three Q e f i)
include h

theorem mate_ok (a : Y) : Mate Q e (m.point a) (m.point (m.mate a)) := by
  obtain ⟨_,v,s⟩ := m.valid m.zero a
  have p := h.ground.2.moves
  have eq := p.single m.origin (p.commute m.origin (p.plus_zero v.2.1 m.origin))
    ((projective_plus h _ _ _).mp s)
  exact eq ▸ v

theorem add_ok (a b : Y) : Plus Q e f (m.point a) (m.point b) (m.point (m.add a b)) := by
  obtain ⟨_,v,s⟩ := m.valid a (m.mate b)
  obtain rfl := v.unique h ((m.mate_ok h b).reverse h)
  exact (projective_plus h _ _ _).mp s

theorem multiple_ok (a : Y) (g : Numeral Q e f n x) :
    Times Q e f (m.point a) x (m.point (m.multiple a n)) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  refine Nat.rec (motive := fun n => ∀ x, Numeral Q e f n x →
    Times Q e f (m.point a) x (m.point (m.multiple a n))) ?_ ?_ n x g
  · intro x hx
    obtain rfl := p.zero_unique hx m.origin
    exact CodeDraw.times_zero h (m.axis a) m.origin
  · rintro j ih x ⟨y,gy,s⟩
    obtain ⟨_,z⟩ := p.product_exists r t (m.axis a) s.1
    have v := p.left_dist r t h.no_box s (ih y gy) (p.times_one r (m.axis a)) z
    exact p.single m.origin v (m.add_ok h (m.multiple a j) a) ▸ z

theorem unit_mate (a : Y) (ha : NormGraph Q e f (m.point a) e) :
    Q (m.point a) (m.point (m.mate a)) ∧ Opposite Q e f (m.point a) (m.point (m.mate a)) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ca,norm⟩ := ha
  obtain ⟨z,s⟩ := p.solve m.origin ca.1 (zero_axis m.origin)
  have rz := ((p.vertical m.origin).mpr s).axes.2.1
  obtain ⟨_,prod⟩ := p.product_exists r t ca.2.1 rz
  have sum := p.left_dist r t h.no_box s norm prod (CodeDraw.times_zero h ca.2.1 m.origin)
  have hit : Q (m.point a) z :=
    (h.symmetric _ _).mpr ((ca.2.2 _ rz).mpr ⟨_,h.drawing_comm prod,_,m.origin,sum⟩)
  have eq := (m.mate_ok h a).unique h ⟨m.axis a,rz,.inr hit⟩
  exact ⟨eq.symm ▸ hit,_,m.origin,eq.symm ▸ s⟩

theorem scaled (a b : Y) (edge : Q (m.point a) (m.point b))
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) :
    Times Q e f (m.point a) w (m.point (m.mate (m.multiple b n.succ))) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,g,_⟩ := id inv
  obtain ⟨_,ax⟩ := p.product_exists r t (m.axis a) g.2.1
  have bd := m.multiple_ok h b hd
  have hit := preserve_edge h (m.axis a) (m.axis b) edge ⟨n,hd⟩ inv ax bd
  have eq := (m.mate_ok h (m.multiple b n.succ)).unique h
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
