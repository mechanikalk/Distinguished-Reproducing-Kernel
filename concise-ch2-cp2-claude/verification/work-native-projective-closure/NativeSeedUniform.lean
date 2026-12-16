import NativeSeedOrbitSums

/-! A single shift operation on named inputs suffices to realize every
finite label. For a unit direction q the neighbours of ±(n+1)q are
∓q/(n+1). Repeated addition constructs both signed components. -/
set_option genInjectivity false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i d w x y z a b : X} {n : Nat} {j : Int}

private theorem swap_last (h : Three Q e f i) (ab : Times Q e f a b x)
    (aw : Times Q e f a w y) (yb : Times Q e f y b z) : Times Q e f x w z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,gw,_⟩ := id aw
  obtain ⟨_,_,ga,gg,_⟩ := id ab
  obtain ⟨_,bw⟩ := p.product_exists r t gg.2.1 gw.2.1
  obtain ⟨_,prod⟩ := p.product_exists r t ga.1 (product_axis bw)
  obtain ⟨_,out⟩ := p.product_exists r t (product_axis ab) gw.2.1
  have eq := (p.mul_assoc r t h.no_box ab bw out prod).trans
    (p.mul_assoc r t h.no_box aw (h.drawing_comm bw) yb prod).symm
  exact eq ▸ out

namespace Machine
variable {Y : Type} (m : Machine Q e i Y)

def component (q : Y) (n : Nat) : Int → Y
  | .ofNat r => m.multiple (m.mate (m.multiple (m.mate q) n.succ)) r
  | .negSucc r => m.multiple (m.mate (m.multiple q n.succ)) r.succ

def read (c : GaussianCode) :=
  m.add (m.component m.one c.den c.re) (m.component m.imag c.den c.im)

variable (h : Three Q e f i)
include h

theorem component_ok (q : Y) (unit : NormGraph Q e f (m.point q) e)
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) (tr : IntegerReading Q e f j x)
    (prod : Times Q e f (m.point q) x y) :
    Times Q e f y w (m.point (m.component q n j)) := by
  obtain ⟨edge,opp⟩ := m.unit_mate h q unit
  cases j with
  | ofNat r =>
    have pos := m.scaled h q (m.mate q) edge hd inv
    exact swap_last h prod pos (m.multiple_ok h _ (n:=r) tr)
  | negSucc r =>
    obtain ⟨t,ht,u,hu,op⟩ := tr
    have rev : Opposite Q e f x t := ⟨u,hu,h.ground.2.moves.commute hu op⟩
    have neg := m.scaled h (m.mate q) q ((h.symmetric _ _).mp edge) hd inv
    exact swap_last h (opposite_product h opp rev prod) neg
      (m.multiple_ok h _ (n:=r.succ) ht)

theorem read_ok (c : GaussianCode) : PointEncoded Q e f i c (m.point (m.read c)) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have normOne : NormGraph Q e f (m.point m.one) e := by
    rw [m.unit]
    exact ⟨e,p.conj_unit r,p.one_times (.inl rfl)⟩
  have normImag : NormGraph Q e f (m.point m.imag) e := by
    rw [m.direction]
    obtain ⟨_,star,_,unit⟩ := h.imag_unit
    exact ⟨_,star,h.drawing_comm unit⟩
  obtain ⟨j,k,n⟩ := c
  obtain ⟨x,hx⟩ := CodeDraw.literal h j
  obtain ⟨y,hy⟩ := CodeDraw.literal h k
  obtain ⟨d,hd⟩ := CodeDraw.number h n.succ
  obtain ⟨w,rw,_,inv,_⟩ := p.right_inverse r t (numeral_radial hd) (h.mark_nonzero ⟨n,hd⟩)
  have rx := h.signed_axis ⟨_,hx⟩
  obtain ⟨_,iy⟩ := p.product_exists r t (term_axis h (t:=.imag) rfl) (h.signed_axis ⟨_,hy⟩)
  have oneX : Times Q e f (m.point m.one) x x := by rw [m.unit]; exact p.one_times rx
  have left := m.component_ok h m.one normOne hd inv hx oneX
  have right := m.component_ok h m.imag normImag hd inv hy (m.direction.symm ▸ iy)
  obtain ⟨_,sum⟩ := p.sum_exists m.origin rx (product_axis iy)
  obtain ⟨_,val⟩ := p.product_exists r t sum.1 rw
  have eq := p.single m.origin (p.right_dist r t h.no_box sum left right val)
    (m.add_ok h (m.component m.one n j) (m.component m.imag n k))
  exact CodeDraw.fraction h hx hy hd iy sum inv (eq ▸ val)

#print axioms component
#print axioms read
#print axioms component_ok
#print axioms read_ok
end Machine

theorem uniform_of_machine {Y : Type} (h : Three Q e f i) (m : Machine Q e i Y) :
    Uniform Q e f i :=
  fun C _ => ⟨fun n => m.point (m.read (C n)),fun n => m.read_ok h (C n)⟩

theorem uniform_iff_shift (h : Three Q e f i) : Uniform Q e f i ↔ ShiftData Q e f i := by
  refine ⟨shift_data h,fun d => ?_⟩
  obtain ⟨m⟩ := machine h d
  exact uniform_of_machine h m

#print axioms uniform_of_machine
#print axioms uniform_iff_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
