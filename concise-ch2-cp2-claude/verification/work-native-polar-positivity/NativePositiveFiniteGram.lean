import NativePositiveFiniteClosure
import NativePositiveRows

/-! The compact Gram argument on finite drawings. Projection coefficients
and residuals remain drawable, so only the local positivity theorem is
needed. The conclusion becomes literal equality for pairs of labels. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i x y z q t : X} {s : Bool}

def RowPoint.FiniteDrawing (f i : X) (u : RowPoint Q e) :=
  Drawn Q e f i u.first ∧ Drawn Q e f i u.second

namespace LocalBook.Three
open RowPoint (Rep Zero Pair Domain Value Quad Spr FiniteDrawing)
variable {u v : RowPoint Q e} (h : Three Q e f i)
include h

theorem drawn_quadrance_row (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (hq : Quadrance Q e f true x y q) : Origin Q q ↔ SameRow Q x y := by
  refine ⟨?_,h.zero_of_row hq⟩
  intro hz
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have copy := hq
  obtain ⟨_,_,⟨_,fxx,_,fyy,ab⟩,_,inv,_,fxy,_,cc,_,cd,_⟩ := copy
  have eq := (h.gram_equal ⟨_,fxx,_,fyy,ab⟩ fxy cc cd hq).mp hz
  have nb := (p.factors_nonzero r s ab (p.factors_nonzero r s inv (p.unit_from_reflection r)).1).2
  obtain ⟨t,ht,bc,da⟩ := h.gram_ratios fyy fxy cc ab (eq ▸ cd) nb
  obtain ⟨v,m⟩ := p.gram_multiple r s ht y
  obtain ⟨z,a⟩ := p.point_solve r v x
  obtain ⟨w,one⟩ := p.solve hz (.inl rfl) ht
  have zx := p.gram_residual r s h.no_box m a one fxx (h.signed_hermitian fxy cc) da
  have zy := p.gram_residual r s h.no_box m a one fxy fyy bc
  obtain ⟨_,_,_,zz,nw,sum,ho⟩ := h.gram_residual_zero m a one zx zy
  have dt := h.drawn_division (h.drawn_form hx hy fxy) (h.drawn_form hy hy fyy) nb bc
  have dw := h.drawn_difference dt ⟨.one,rfl⟩ one
  have dz := h.drawn_residual hx (h.drawn_scale dt hy m) a
  obtain ⟨oj,ol⟩ := h.nonneg_vanish (h.drawn_diagonal dz zz) (h.drawn_norm_nonnegative dw nw) sum ho
  have oz := (h.drawn_definite dz zz).mp oj
  obtain ⟨_,cw,mw⟩ := nw
  have ow := (p.norm_zero r s cw (h.drawing_comm mw)).mp ol
  exact h.gram_projected_row m a one oz ow

theorem drawn_row_iff (gx : Rep f u x) : FiniteDrawing f i u ↔ DrawnPoint Q e f i x :=
  ⟨fun hu => ⟨_,_,gx,hu⟩,fun hx => h.drawn_labels hx gx⟩

theorem finite_row_no_loop (hu : FiniteDrawing f i u) : ¬ RowPoint.Edge f u u := by
  obtain ⟨_,gx⟩ := h.row_onto u
  exact fun g => h.drawn_no_loop ((h.drawn_row_iff gx).mp hu) ((h.row_edge gx gx).mp g)

theorem finite_row_definite (hu : FiniteDrawing f i u) (hp : Pair f u u z) :
    Origin Q z ↔ Zero u := by
  obtain ⟨_,gx⟩ := h.row_onto u
  exact (h.drawn_definite ((h.drawn_row_iff gx).mp hu)
    ((h.row_pair gx gx).mp hp)).trans (h.row_zero gx).symm

theorem finite_row_compact (hu : FiniteDrawing f i u) (hv : FiniteDrawing f i v) :
    Domain f true u v := by
  obtain ⟨_,gx⟩ := h.row_onto u
  obtain ⟨_,gy⟩ := h.row_onto v
  exact (h.row_domain gx gy).mpr
    (h.drawn_compact ((h.drawn_row_iff gx).mp hu) ((h.drawn_row_iff gy).mp hv))

theorem finite_row_quadrance (hu : FiniteDrawing f i u) (hv : FiniteDrawing f i v)
    (hq : Quad f true u v q) : Origin Q q ↔ u=v := by
  obtain ⟨_,gx⟩ := h.row_onto u
  obtain ⟨_,gy⟩ := h.row_onto v
  exact (h.drawn_quadrance_row ((h.drawn_row_iff gx).mp hu) ((h.drawn_row_iff gy).mp hv)
    ((h.row_quadrance gx gy).mp hq)).trans (h.row_equal gx gy)

theorem finite_row_readings (hu : FiniteDrawing f i u) (hv : FiniteDrawing f i v)
    (g : Value f s u v q t) : FiniteReal Q e f q ∧ FiniteReal Q e f t := by
  obtain ⟨_,gx⟩ := h.row_onto u
  obtain ⟨_,gy⟩ := h.row_onto v
  exact h.drawn_readings ((h.drawn_row_iff gx).mp hu) ((h.drawn_row_iff gy).mp hv)
    ((h.row_value gx gy).mp g)

#print axioms drawn_quadrance_row
#print axioms drawn_row_iff
#print axioms finite_row_no_loop
#print axioms finite_row_definite
#print axioms finite_row_compact
#print axioms finite_row_quadrance
#print axioms finite_row_readings
end LocalBook.Three
end Concise.NativeIncidenceDiagram
