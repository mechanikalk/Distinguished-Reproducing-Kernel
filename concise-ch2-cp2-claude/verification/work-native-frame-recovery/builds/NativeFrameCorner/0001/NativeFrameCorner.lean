import NativeFrameHeight

/-! A test for an auxiliary unit uses only incidences and the first
mark. The two probes at the corner calibrate the second direction.
Neither scalar operations nor an additional joint solution occur in
the test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner Scale AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

def Auxiliary (Q : X → X → Prop) (e g : X) :=
  Normal Q e g ∧ ∃ k, Corner Q e g k ∧ Same Q k g e

variable (h : Three Q e f i)
include h

theorem first_label (gx : Grid Q e f a b x) (same : Same Q e c x)
    (rc : Radial Q e c) : a=c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  exact p.grid.strip_eq (fun v hv => (same v hv).trans (gx.2.2.1 v hv).symm)
    rc ho (p.on_axis gx.1 ho)

theorem vertical_normal (ho : Origin Q o) (gx : Grid Q e f a b x) :
    Normal Q e x ↔ a=o := by
  constructor
  · intro normal
    exact first_label h gx (fun v hv => ⟨fun hit => False.elim (ho _ hit),
      fun hit => False.elim (normal v hv ((h.symmetric _ _).mp hit))⟩) (zero_axis ho)
  · rintro rfl v hv hit
    exact ho _ ((gx.2.2.1 _ hv).mpr ((h.symmetric _ _).mp hit))

theorem vertical_axis (ho : Origin Q o) (gg : Grid Q e f o t g) (nt : ¬ Origin Q t)
    (gz : Grid Q e f a b z) (rad : Radial Q g z) : a=o := by
  obtain ⟨_,p,_,proj,_⟩ := h.ground
  apply p.zero_unique _ ho
  intro v hit
  obtain ⟨_,_,_,_,height⟩ := proj _ _ _ _ gz (fun pair => pair.1 _ hit) (zero_axis ho)
  have zero := p.on_axis (zero_axis (e:=e) ho) ho
  have hz := height _ _ _ gz zero (.inr (fun ⟨_,edge,_⟩ => ho _ edge))
  exact nt (((hz.trans (height _ _ _ gz gg rad).symm)) ▸ ho)

theorem height_test (ho : Origin Q o) (gg : Grid Q e f o t g) (nt : ¬ Origin Q t)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) :
    Same Q g x y ↔ b=d := by
  refine ⟨height_equal h ho gg nt gx gy,?_⟩
  rintro rfl z rad
  obtain ⟨_,_,gz⟩ := h.ground.2.moves.grid.cover z
  obtain rfl := vertical_axis h ho gg nt gz rad
  exact (height_probe h ho gx gz).symm.trans (height_probe h ho gy gz)

theorem corner_labels (ho : Origin Q o) (gg : Grid Q e f o t g)
    (ck : Corner Q e g k) : Grid Q e f e t k := by
  obtain ⟨_,_,gk⟩ := h.ground.2.moves.grid.cover k
  obtain rfl := first_label h gk ck.1 (.inl rfl)
  obtain rfl := height_equal_all h ho gg gg gk ck.2
  exact gk

theorem corner_of_labels (ho : Origin Q o) (gg : Grid Q e f o t g) (nt : ¬ Origin Q t)
    (gk : Grid Q e f e t k) : Corner Q e g k :=
  ⟨gk.2.2.1,(height_test h ho gg nt gg gk).mpr rfl⟩

theorem base_auxiliary : Auxiliary Q e f := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have gf := p.mark_from_projection pr (p.unit_from_reflection r) ho
  obtain ⟨_,x,k,gx,corner,same⟩ := p.commute ho (p.plus_zero (.inl rfl) ho)
  have eq := (p.row_labels r pr h.no_box gf gx).mpr ⟨rfl,rfl⟩
  exact ⟨(vertical_normal h ho gf).mpr rfl,k,corner,fun z hz => (eq z).trans (same z hz)⟩

#print axioms first_label
#print axioms height_test
#print axioms corner_labels
#print axioms base_auxiliary
end Concise.NativeIncidenceDiagram.LocalBook.Profile
