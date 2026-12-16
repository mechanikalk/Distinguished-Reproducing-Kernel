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
variable (m : Machine Q e f i) (o : Named Q e f i)

def component (q : Named Q e f i) (n : Nat) : Int → Named Q e f i
  | .ofNat r => m.multiple o (m.mate o (m.multiple o (m.mate o q) n.succ)) r
  | .negSucc r => m.multiple o (m.mate o (m.multiple o q n.succ)) r.succ

def read (one imag : Named Q e f i) (c : GaussianCode) :=
  m.add o (m.component o one c.den c.re) (m.component o imag c.den c.im)

variable (h : Three Q e f i) (ho : Origin Q o.point)
include h ho

theorem component_ok (q : Named Q e f i) (unit : NormGraph Q e f q.point e)
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) (tr : IntegerReading Q e f j x)
    (prod : Times Q e f q.point x y) :
    Times Q e f y w (m.component o q n j).point := by
  obtain ⟨edge,opp⟩ := m.unit_mate o h ho q unit
  cases j with
  | ofNat r =>
    have pos := m.scaled o h ho q (m.mate o q) edge hd inv
    exact swap_last h prod pos (m.multiple_ok o h ho _ (n:=r) tr)
  | negSucc r =>
    obtain ⟨t,ht,u,hu,op⟩ := tr
    have rev : Opposite Q e f x t := ⟨u,hu,h.ground.2.moves.commute hu op⟩
    have neg := m.scaled o h ho (m.mate o q) q ((h.symmetric _ _).mp edge) hd inv
    exact swap_last h (opposite_product h opp rev prod) neg
      (m.multiple_ok o h ho _ (n:=r.succ) ht)

theorem read_ok (one imag : Named Q e f i) (real : one.point=e) (pure : imag.point=i)
    (c : GaussianCode) : PointEncoded Q e f i c (m.read o one imag c).point := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have normOne : NormGraph Q e f one.point e := by
    rw [real]
    exact ⟨e,p.conj_unit r,p.one_times (.inl rfl)⟩
  have normImag : NormGraph Q e f imag.point e := by
    rw [pure]
    obtain ⟨_,star,_,unit⟩ := h.imag_unit
    exact ⟨_,star,h.drawing_comm unit⟩
  obtain ⟨j,k,n⟩ := c
  obtain ⟨x,hx⟩ := CodeDraw.literal h j
  obtain ⟨y,hy⟩ := CodeDraw.literal h k
  obtain ⟨d,hd⟩ := CodeDraw.number h n.succ
  obtain ⟨w,rw,_,inv,_⟩ := p.right_inverse r t (numeral_radial hd) (h.mark_nonzero ⟨n,hd⟩)
  have rx := h.signed_axis ⟨_,hx⟩
  obtain ⟨_,iy⟩ := p.product_exists r t (term_axis h (t:=.imag) rfl) (h.signed_axis ⟨_,hy⟩)
  have oneX : Times Q e f one.point x x := by rw [real]; exact p.one_times rx
  have left := m.component_ok o h ho one normOne hd inv hx oneX
  have right := m.component_ok o h ho imag normImag hd inv hy (pure.symm ▸ iy)
  obtain ⟨_,sum⟩ := p.sum_exists ho rx (product_axis iy)
  obtain ⟨_,val⟩ := p.product_exists r t sum.1 rw
  have eq := p.single ho (p.right_dist r t h.no_box sum left right val)
    (m.add_ok o h ho (m.component o one n j) (m.component o imag n k))
  exact CodeDraw.fraction h hx hy hd iy sum inv (eq ▸ val)

#print axioms component
#print axioms read
#print axioms component_ok
#print axioms read_ok
end Machine

theorem uniform_of_machine (h : Three Q e f i) (m : Machine Q e f i) : Uniform Q e f i := by
  obtain ⟨z,hz⟩ := h.ground.2.reflection.origin
  let o : Named Q e f i := ⟨z,_,CodeDraw.zero h hz⟩
  let one : Named Q e f i := ⟨e,_,CodeDraw.one h⟩
  let imag : Named Q e f i := ⟨i,_,CodeDraw.imag h⟩
  intro C _
  exact ⟨fun n => (m.read o one imag (C n)).point,
    fun n => m.read_ok o h hz one imag rfl rfl (C n)⟩

theorem uniform_iff_shift (h : Three Q e f i) : Uniform Q e f i ↔ ShiftData Q e f i := by
  refine ⟨shift_data h,fun d => ?_⟩
  obtain ⟨m⟩ := machine h d
  exact uniform_of_machine h m

#print axioms uniform_of_machine
#print axioms uniform_iff_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
