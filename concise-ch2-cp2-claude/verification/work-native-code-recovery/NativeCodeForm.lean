import NativeCodeCross
import NativeCodeCompleteness

/-! A code presents two fractions with the same positive denominator.
Clearing it identifies this presentation with the point encoding.
Normalization asserts equality by cross products, allowing more than
one presentation of the same value. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Form
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x : X}

def ofCode (z : GaussianCode) : Form :=
  ⟨⟨.lit z.re,.nat z.den.succ⟩,⟨.lit z.im,.nat z.den.succ⟩⟩

theorem at_code (h : Three Q e f i) {z : GaussianCode} {x : X} :
    (ofCode z).At Q e f i x ↔ PointEncoded Q e f i z x := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  have ir := term_axis h (t:=.imag) rfl
  have forward {y : X} (g : (ofCode z).At Q e f i y) : PointEncoded Q e f i z y := by
    obtain ⟨_,_,_,⟨d,a,hd,ha,pos,_,da⟩,⟨_,b,hd',hb,_,_,db⟩,ib,sum⟩ := g
    obtain rfl := unique_int h hd hd'
    obtain ⟨_,im⟩ := m.product_exists r t ir (product_axis db)
    obtain ⟨_,cd⟩ := m.product_exists r t (product_axis ib) pos.axis
    obtain ⟨_,dy⟩ := m.product_exists r t pos.axis sum.1
    have eq := m.mul_assoc r t h.no_box ib (h.drawing_comm db) cd im
    have add := m.left_dist r t h.no_box sum da (h.drawing_comm cd) dy
    exact (encoded_iff_multiplied h).mpr ⟨a,b,_,_,_,ha,hb,hd,eq.symm ▸ im,add,dy⟩
  refine ⟨forward,fun enc => ?_⟩
  obtain ⟨a,b,d,_,_,ha,hb,hd,_⟩ := (encoded_iff_multiplied h).mp enc
  have pos : PositiveMark Q e f d := ⟨_,hd⟩
  obtain ⟨u,ru,du,_⟩ := m.divide t pos.axis (h.mark_nonzero pos) (h.signed_axis ⟨_,ha⟩)
  obtain ⟨v,rv,dv,_⟩ := m.divide t pos.axis (h.mark_nonzero pos) (h.signed_axis ⟨_,hb⟩)
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,iv⟩ := m.product_exists r t ir rv
  obtain ⟨y,sum⟩ := m.sum_exists ho ru (product_axis iv)
  have g : (ofCode z).At Q e f i y :=
    ⟨u,v,_,⟨d,a,hd,ha,pos,⟨_,ha⟩,du⟩,⟨d,b,hd,hb,pos,⟨_,hb⟩,dv⟩,iv,sum⟩
  exact h.code_unique (forward g) enc ▸ g

theorem normalize (h : Three Q e f i) {s : Form} (g : s.At Q e f i x) :
    ∃ z, Form.Equal s (ofCode z) Q e f := by
  obtain ⟨z,enc⟩ := complete_code h (h.drawn_iff_gaussian.mpr g.finite)
  exact ⟨z,(Form.test h g ((at_code h).mpr enc)).mp rfl⟩

#print axioms ofCode
#print axioms at_code
#print axioms normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Form
