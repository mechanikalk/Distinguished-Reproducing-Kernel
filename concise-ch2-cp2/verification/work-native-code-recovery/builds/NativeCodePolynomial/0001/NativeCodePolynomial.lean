import NativeCodeFraction

/-! A pair of fractions describes a complex point over any marked diagram.
Build polynomial operations on the expressions and prove correctness by
the incidence laws. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

structure Form where
  re : Part
  im : Part

namespace Form
def At (s : Form) (Q : X → X → Prop) (e f i x : X) :=
  ∃ r j t, s.re.At Q e f r ∧ s.im.At Q e f j ∧ Times Q e f i j t ∧ Plus Q e f r t x

def nil : Form := ⟨Part.nil,Part.nil⟩
def unit : Form := ⟨Part.unit,Part.nil⟩
def imag : Form := ⟨Part.nil,Part.unit⟩
def sum (s t : Form) : Form := ⟨s.re.sum t.re,s.im.sum t.im⟩
def scale (s : Form) (d : Part) : Form := ⟨s.re.product d,s.im.product d⟩
def turn (s : Form) : Form := ⟨s.im.opposite,s.re⟩
def product (s t : Form) : Form := (s.scale t.re).sum (s.turn.scale t.im)

variable {s t : Form}

theorem At.finite (g : s.At Q e f i x) : FiniteGaussian Q e f i x := by
  obtain ⟨_,_,_,a,b,m,p⟩ := g
  exact ⟨_,_,_,a.real,b.real,m,p⟩

theorem At.axis (g : s.At Q e f i x) : Radial Q e x := by
  obtain ⟨_,_,_,_,_,_,p⟩ := g
  exact p.1

variable (h : Three Q e f i)
include h

theorem lift {d : Part} (g : d.At Q e f x) :
    At ⟨d,Part.nil⟩ Q e f i x := by
  obtain ⟨_,m,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  exact ⟨x,o,o,g,Part.zero h ho,⟨i,e,m.on_axis ir ho,m.on_axis (.inl rfl) ho,ir⟩,
    m.plus_zero (h.real_axis g.real) ho⟩

theorem zero (ho : Origin Q x) : nil.At Q e f i x := lift h (Part.zero h ho)
theorem one : unit.At Q e f i e := lift h (Part.one h)
theorem imaginary : imag.At Q e f i i := by
  obtain ⟨_,m,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  exact ⟨o,e,i,Part.zero h ho,Part.one h,m.times_one r ir,m.commute ho (m.plus_zero ir ho)⟩

theorem At.add (g : s.At Q e f i x) (l : t.At Q e f i y) (add : Plus Q e f x y z) :
    (s.sum t).At Q e f i z := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,_,_,ra,rb,ic,ax⟩ := g
  obtain ⟨_,_,_,rd,rk,it,dy⟩ := l
  obtain ⟨_,ad⟩ := m.sum_exists ho (h.real_axis ra.real) (h.real_axis rd.real)
  obtain ⟨_,bk⟩ := m.sum_exists ho (h.real_axis rb.real) (h.real_axis rk.real)
  obtain ⟨_,im⟩ := m.product_exists r d ir bk.1
  have ct := m.left_dist r d h.no_box bk ic it im
  obtain ⟨_,cd⟩ := m.sum_exists ho (product_axis ic) (h.real_axis rd.real)
  obtain ⟨_,xd⟩ := m.sum_exists ho ax.1 (h.real_axis rd.real)
  have acd := m.regroup r d h.no_box ax cd xd
  have cad := m.regroup r d h.no_box cd (m.commute ho ad) (m.commute ho acd)
  have txd := m.regroup r d h.no_box (m.commute ho dy) (m.commute ho xd) (m.commute ho add)
  exact ⟨_,_,_,ra.add h rd ad,rb.add h rk bk,im,
    m.regroup r d h.no_box (m.commute ho cad) ct (m.commute ho txd)⟩

theorem At.scale {d : Part} (g : s.At Q e f i x) (l : d.At Q e f y) (mul : Times Q e f x y z) :
    (s.scale d).At Q e f i z := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,ra,rb,ic,ax⟩ := g
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  have ry := h.real_axis l.real
  obtain ⟨_,ay⟩ := m.product_exists r pr (h.real_axis ra.real) ry
  obtain ⟨_,by'⟩ := m.product_exists r pr (h.real_axis rb.real) ry
  obtain ⟨_,cy⟩ := m.product_exists r pr (product_axis ic) ry
  obtain ⟨_,im⟩ := m.product_exists r pr ir (product_axis by')
  exact ⟨_,_,_,ra.mul h l ay,rb.mul h l by',
    (m.mul_assoc r pr h.no_box ic by' cy im).symm ▸ im,m.right_dist r pr h.no_box ax ay cy mul⟩

theorem At.turn (g : s.At Q e f i x) (mul : Times Q e f i x z) :
    s.turn.At Q e f i z := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ra,rb,ic,ax⟩ := g
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,ia⟩ := m.product_exists r pr ir (h.real_axis ra.real)
  obtain ⟨_,mb⟩ := m.product_exists r pr (product_axis ii) (h.real_axis rb.real)
  obtain ⟨_,ipc⟩ := m.product_exists r pr ir (product_axis ic)
  have nb := m.neg_one_mul r pr h.no_box opp mb
  have eq := m.mul_assoc r pr h.no_box ii ic mb ipc
  exact ⟨_,_,_,rb.neg h nb,ra,ia,
    m.commute ho (m.left_dist r pr h.no_box ax ia (eq.symm ▸ ipc) mul)⟩

theorem At.mul (g : s.At Q e f i x) (l : t.At Q e f i y) (mul : Times Q e f x y z) :
    (s.product t).At Q e f i z := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,ra,rb,ic,ay⟩ := l
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,xa⟩ := m.product_exists r pr g.axis (h.real_axis ra.real)
  obtain ⟨_,xi⟩ := m.product_exists r pr g.axis ir
  obtain ⟨_,xc⟩ := m.product_exists r pr g.axis (product_axis ic)
  obtain ⟨_,xb⟩ := m.product_exists r pr (product_axis xi) (h.real_axis rb.real)
  have eq := m.mul_assoc r pr h.no_box xi ic xb xc
  exact (g.scale h ra xa).add h ((g.turn h (h.drawing_comm xi)).scale h rb (eq ▸ xb))
    (m.left_dist r pr h.no_box ay xa xc mul)

#print axioms At.add
#print axioms At.mul
end Form
end Concise.NativeIncidenceDiagram.LocalBook.Profile
