import NativeSeedCoordinates

/-! Three readings against a common probe. Stand at the second unit,
at the foot of the chosen row, then at the chosen site. The recorded
answers are scalar sites with the same incidence responses. -/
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


def Slice (Q : X → X → Prop) (e f a b c t d z : X) :=
  ∃ o x y k, Origin Q o ∧ Grid Q e f a b x ∧ Grid Q e f o b y ∧ Grid Q e f e c k ∧
    Radial Q e t ∧ Radial Q e d ∧ Radial Q e z ∧
    Same Q k f t ∧ Same Q k y d ∧ Same Q k x z

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem vertical_value (ho : Origin Q o) (gk : Grid Q e f e c k) (gy : Grid Q e f o b y)
    (ct : Conjugate Q e f c t) (bt : Times Q e f b t d) : Pairing Q e f y k d := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  exact ⟨_,_,_,_,_,_,_,_,gy,gk,p.conj_unit r,ct,p.times_one r gy.1,bt,
    p.commute ho (p.plus_zero (product_axis bt) ho)⟩

theorem slice : Slice Q e f a b c t d z ↔
    Conjugate Q e f c t ∧ Times Q e f b t d ∧ Plus Q e f a d z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  have er : Radial Q e e := .inl rfl
  have gf {o} (ho : Origin Q o) := p.mark_from_projection pr (p.unit_from_reflection r) ho
  constructor
  · rintro ⟨o,x,y,k,ho,gx,gy,gk,rt,rd,rz,st,sd,sz⟩
    obtain ⟨_,ct⟩ := p.conjugate_exists r gk.2.1
    obtain rfl := p.pairing_unique r pr ((h.column_test ho gk rt f).mp st)
      (h.vertical_value ho gk (gf ho) ct (p.one_times ct.2.1))
    obtain ⟨_,bt⟩ := p.product_exists r pr gx.2.1 ct.2.1
    obtain rfl := p.pairing_unique r pr ((h.column_test ho gk rd y).mp sd)
      (h.vertical_value ho gk gy ct bt)
    obtain ⟨w,add⟩ := p.sum_exists ho gx.1 (product_axis bt)
    have val : Pairing Q e f x k w :=
      ⟨_,_,_,_,_,_,_,_,gx,gk,p.conj_unit r,ct,p.times_one r gx.1,bt,add⟩
    exact ⟨ct,bt,p.pairing_unique r pr val ((h.column_test ho gk rz x).mp sz) ▸ add⟩
  · rintro ⟨ct,bt,add⟩
    obtain ⟨o,ho⟩ := r.origin
    have ra := ((p.vertical ho).mpr add).axes.1
    have rb : Radial Q e b := by obtain ⟨_,_,g,_⟩ := bt; exact g.1
    obtain ⟨x,gx⟩ := p.make a b ra rb
    obtain ⟨y,gy⟩ := p.make o b (zero_axis ho) rb
    obtain ⟨k,gk⟩ := p.make e c er ct.1
    exact ⟨o,x,y,k,ho,gx,gy,gk,ct.2.1,product_axis bt,add.1,
      (h.column_test ho gk ct.2.1 f).mpr
        (h.vertical_value ho gk (gf ho) ct (p.one_times ct.2.1)),
      (h.column_test ho gk (product_axis bt) y).mpr (h.vertical_value ho gk gy ct bt),
      (h.column_test ho gk add.1 x).mpr
        ⟨_,_,_,_,_,_,_,_,gx,gk,p.conj_unit r,ct,p.times_one r ra,bt,add⟩⟩

#print axioms Slice
#print axioms slice
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
