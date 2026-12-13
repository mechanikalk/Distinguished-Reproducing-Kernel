import NativeCodeCentral
import NativeCodePhaseAction

/-! A single orbit of period four on rows already forces contact.
Testing the second image for incidence is therefore unnecessary. -/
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

variable {S T : X → X → Prop} {j m d r t : X}

def FourAt (Q : X → X → Prop) (e : X) (S : X → X → Prop) :=
  ∃ x y z w, S e x ∧ S x y ∧ S y z ∧ S z w ∧ SameRow Q w e ∧ ¬ SameRow Q y e

variable (h : Three Q e f i)
include h

theorem Central.radial (g : Central Q e f S) (rx : Radial Q e x) (sx : S x y) :
    Radial Q e y := by
  obtain ⟨_,mx⟩ := (mirror_action h).total y
  exact fixed_axis h mx (g.1.unique h sx
    ((g.2 _ (mirror_action h) (mirror_axis h rx) mx).mp sx))

theorem unit_scale (rx : Radial Q e x) : PhaseTurn Q e f x e x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have one := p.on_axis (.inl rfl) ho
  have gx := p.on_axis rx ho
  exact (phase_scale h rx).mpr
    ⟨rx,_,_,_,_,one,p.times_one r rx,⟨x,e,gx,one,rx⟩,gx⟩

theorem other_root (rx : Radial Q e x) (sq : Times Q e f x x e) (ne : x≠e) :
    Opposite Q e f e x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨s,add⟩ := p.sum_exists ho (.inl rfl) rx
  obtain ⟨_,mul⟩ := p.product_exists r t rx add.1
  have eq := p.single ho (p.left_dist r t h.no_box add (p.times_one r rx) sq mul)
    (p.commute ho add)
  refine ⟨s,?_,add⟩
  rcases p.origin_split r add.1 with zero|nz
  · exact zero
  · exact False.elim (ne (p.right_cancel r t h.no_box nz (eq ▸ mul) (p.one_times add.1)))

theorem Central.contact (g : Central Q e f S) (orbit : FourAt Q e S) : Touch Q e S := by
  obtain ⟨x,y,z,w,sx,sy,sz,sw,back,diff⟩ := orbit
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ry := g.radial h (g.axis h sx) sy
  have ph := phase_image g.1 sy sw (phase_image g.1 sx sz (unit_scale h ry))
  have gy := p.on_axis ry ho
  obtain ⟨_,_,gw⟩ := p.grid.cover w
  obtain ⟨rfl,_⟩ := (p.row_labels r t h.no_box (p.on_axis (.inl rfl) ho) gw).mp
    (fun j => (back j).symm)
  have sq := ph e y e (pair_first h gy) (pair_first h gw)
  have ne : y≠e := fun eq => diff (eq ▸ (show SameRow Q y y from fun _ => Iff.rfl))
  exact ⟨x,y,sx,sy,(h.edge_pairing (pair_first h gy)).mpr (other_root h ry sq ne)⟩

#print axioms Central.radial
#print axioms other_root
#print axioms Central.contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile
