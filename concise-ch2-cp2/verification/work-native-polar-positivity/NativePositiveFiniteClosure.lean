import NativePositiveFinitePlane

/-! A finite affine grid is closed under the operations needed for
projection and both signed readouts wherever division is defined. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid AddPoint Plus Times Pairing Conjugate)
open PencilMoves (drawn_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b t q : X} {s : Bool}

theorem Drawn.sum (hx : Drawn Q e f i x) (hy : Drawn Q e f i y) (g : Plus Q e f x y z) :
    Drawn Q e f i z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨.add a b,x,ha,y,hb,g⟩

theorem Drawn.product (hx : Drawn Q e f i x) (hy : Drawn Q e f i y) (g : Times Q e f x y z) :
    Drawn Q e f i z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨.mul a b,x,ha,y,hb,g⟩

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem drawn_star (hx : Drawn Q e f i x) (g : Conjugate Q e f x y) : Drawn Q e f i y :=
  h.drawn_iff_gaussian.mpr (h.gaussian_conj (h.finite_gaussian hx) g)

theorem drawn_difference (hx : Drawn Q e f i x) (hy : Drawn Q e f i y)
    (g : Plus Q e f y z x) : Drawn Q e f i z := by
  have r := h.ground.2.reflection
  have rx := drawn_axis r hx
  have ry := drawn_axis r hy
  obtain ⟨a,_,op,_⟩ := h.drawing_arithmetic.opposite y ry
  obtain ⟨v,hv⟩ := hy
  exact hx.sum ⟨.neg v,y,hv,op⟩ ((h.drawing_arithmetic.subtract x y a z rx ry op).mp g)

theorem drawn_division (hx : Drawn Q e f i x) (hy : Drawn Q e f i y)
    (ny : ¬ Origin Q y) (g : Times Q e f z y x) : Drawn Q e f i z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨a,ra,_,inv,_⟩ := p.right_inverse r pr (drawn_axis r hy) ny
  obtain ⟨v,hv⟩ := hy
  have da : Drawn Q e f i a := ⟨.inv v,y,hv,inv⟩
  obtain ⟨_,ax⟩ := p.product_exists r pr ra (drawn_axis r hx)
  exact (p.undo r pr h.no_box (h.drawing_comm inv) (h.drawing_comm g) ax).symm ▸ da.product hx ax

theorem drawn_pairing (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (g : Pairing Q e f x y z) : Drawn Q e f i z := by
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,ca,cb,ma,mb,add⟩ := g
  obtain ⟨ax,bx⟩ := h.drawn_labels hx gx
  obtain ⟨ay,by'⟩ := h.drawn_labels hy gy
  exact (ax.product (h.drawn_star ay ca) ma).sum (bx.product (h.drawn_star by' cb) mb) add

theorem drawn_form (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (g : SignedForm Q e f s x y z) : Drawn Q e f i z := by
  obtain ⟨_,p,add⟩ := g
  have de : Drawn Q e f i e := ⟨.one,rfl⟩
  cases s
  · exact h.drawn_difference de (h.drawn_pairing hx hy p) add
  · exact de.sum (h.drawn_pairing hx hy p) add

theorem drawn_scale (ht : Drawn Q e f i t) (hx : DrawnPoint Q e f i x)
    (g : Scale Q e f t x y) : DrawnPoint Q e f i y := by
  obtain ⟨_,_,_,_,_,gx,ma,mb,gy⟩ := g
  obtain ⟨da,db⟩ := h.drawn_labels hx gx
  exact ⟨_,_,gy,ht.product da ma,ht.product db mb⟩

theorem drawn_residual (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (g : AddPoint Q e f y z x) : DrawnPoint Q e f i z := by
  obtain ⟨_,_,_,_,_,_,gy,gz,ma,mb,gx⟩ := g
  obtain ⟨ax,bx⟩ := h.drawn_labels hx gx
  obtain ⟨ay,by'⟩ := h.drawn_labels hy gy
  exact ⟨_,_,gz,h.drawn_difference ax ay ma,h.drawn_difference bx by' mb⟩

theorem drawn_readings (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (g : Metric Q e f s x y q t) :
    FiniteReal Q e f q ∧ FiniteReal Q e f t := by
  obtain ⟨cq,ct,_⟩ := h.normalized g
  obtain ⟨d,⟨_,aa,_,bb,ab⟩,_,inv,_,a,_,c,_,m,tm,k⟩ := g
  obtain ⟨v,hv⟩ := (h.drawn_form hx hx aa).product (h.drawn_form hy hy bb) ab
  have da := h.drawn_form hx hy a
  have dt := (da.product (h.drawn_star da c) m).product ⟨.inv v,d,hv,inv⟩ tm
  exact ⟨h.real_iff_fixed_drawing.mpr ⟨h.drawn_difference ⟨.one,rfl⟩ dt k,cq⟩,
    h.real_iff_fixed_drawing.mpr ⟨dt,ct⟩⟩

#print axioms drawn_star
#print axioms drawn_difference
#print axioms drawn_division
#print axioms drawn_pairing
#print axioms drawn_form
#print axioms drawn_scale
#print axioms drawn_residual
#print axioms drawn_readings
end LocalBook.Three
end Concise.NativeIncidenceDiagram
