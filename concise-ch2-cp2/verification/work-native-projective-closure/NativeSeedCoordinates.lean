import NativeSeedProbe
import NativeSeedLinesGrid

/-! The reversible movements can themselves be constructed before
completion. Agreement of grid labels gives agreement in both slots. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem movements : Movements Q e :=
  ⟨⟨_,h.probe_addition,h.moves.point_solve h.reflection,
    fun nk az av test => h.subtract_probes nk ident test az av⟩,h.dilations⟩

theorem incidence : Incidence Q e f := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  have ne := p.unit_from_reflection r
  obtain ⟨_,ho⟩ := r.origin
  have gf := p.mark_from_projection pr ne ho
  refine ⟨r.origin,ne,?_,pr,p.grid.cover,p.grid.strip,?_,fun x a _ => h.symmetric x a,?_,?_⟩
  · intro x rx hit
    exact ho x ((gf.2.2.1 x rx).mpr ((h.symmetric _ _).mp hit))
  · intro a b x y gx gy
    have eq := (p.row_labels r pr h.no_box gx gy).mpr ⟨rfl,rfl⟩
    exact ⟨eq,fun z => (h.symmetric z x).trans ((eq z).trans (h.symmetric y z))⟩
  · intro o a b x y hz gx gy
    exact (p.grid.vertical_probe gx (p.on_axis gx.2.1 hz) hz (p.on_axis gy.2.1 hz) gy).symm
  · intro x y z g k rad
    exact rad.resolve_right (fun d => d ⟨x,(h.symmetric _ _).mp g,(h.symmetric _ _).mp k⟩)

/-- A scalar on the first axis has the same response to every
probe in a column whose first coordinate is the unit. -/
theorem column (ho : Origin Q o) (gk : Grid Q e f e c k) (rt : Radial Q e t) :
    Pairing Q e f t k t := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨_,cc⟩ := p.conjugate_exists r gk.2.1
  exact ⟨_,_,_,_,_,_,_,_,p.on_axis rt ho,gk,p.conj_unit r,cc,
    p.times_one r rt,h.drawing_comm (h.mul_zero cc.2.1 ho),p.plus_zero rt ho⟩

theorem column_nonzero (gk : Grid Q e f e c k) : ¬ Origin Q k := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  intro zero
  exact p.unit_from_reflection r ((p.point_labels r gk
    (p.on_axis (zero_axis zero) zero)).1.symm ▸ zero)

theorem column_test (ho : Origin Q o) (gk : Grid Q e f e c k) (rt : Radial Q e t) (x : X) :
    Same Q k x t ↔ Pairing Q e f x k t := by
  have t0 := h.column ho gk rt
  constructor
  · intro sg
    obtain ⟨_,g⟩ := h.moves.pairing_exists h.reflection h.projection x k
    exact h.probe_rows_equal sg g t0 ▸ g
  · exact fun g => h.same_of_probe_rows (h.column_nonzero gk) g t0

#print axioms movements
#print axioms incidence
#print axioms column_test
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
