import NativeContinuityPositive

/-! The mate of a nonzero scalar is obtained by scaling the scalar
by the opposite of the reciprocal of its squared norm. Thus the
scale only needs the ratio computed from that norm. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction
open Flow (Positive)
open NativeIncidencePlane (Origin Radial Plus Times Opposite)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c n u v : X}

theorem mate_factor (p : ReciprocalPanel Q e f i) (nx : NormGraph Q e f x n)
    (mate : Mate Q e x y) (nn : ¬ Origin Q n) (inv : Times Q e f n u e) :
    ∃ v, Opposite Q e f u v ∧ Times Q e f v x y := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,cx,mul⟩ := nx
  have nz := m.factors_nonzero r t mul nn
  have edge := mate.2.2.resolve_left (fun hz => nz.2 hz.1)
  obtain ⟨j,ym,neg⟩ := (cx.2.2 y mate.2.1).mp ((p.symmetric _ _).mp edge)
  have rj := product_axis ym
  have ru := ((p.times_iff _ _ _).mpr inv).2.1
  obtain ⟨v,ju⟩ := m.product_exists r t rj ru
  obtain ⟨_,vn⟩ := m.product_exists r t (product_axis ju) (product_axis mul)
  have eq := m.mul_assoc r t hb ju (p.drawing_comm inv) vn (m.times_one r rj)
  obtain ⟨_,vx⟩ := m.product_exists r t (product_axis ju) cx.1
  obtain ⟨_,out⟩ := m.product_exists r t (product_axis vx) cx.2.1
  have send := m.mul_assoc r t hb vx (p.drawing_comm mul) out (eq ▸ vn)
  have same := m.right_cancel r t hb nz.1 (send ▸ out) ym
  exact ⟨v,m.neg_one_mul r t hb neg ju,same ▸ vx⟩

theorem ratio_sum (m : Mobile Q e f i) (ha : Origin Q a ∨ Positive Q e a)
    (hb : Origin Q b ∨ Positive Q e b) (sum : Plus Q e f a b c) :
    Origin Q c ∨ Positive Q e c := by
  have p := m.panel.moves
  obtain ⟨_,ho⟩ := m.tests.origin
  have r := ((p.vertical ho).mpr sum).axes
  rcases ha with za|pa
  · exact p.single ho (p.plus_zero r.2.1 za) (p.commute ho sum) ▸ hb
  rcases hb with zb|pb
  · exact .inr (p.single ho (p.plus_zero r.1 zb) sum ▸ pa)
  exact .inr (pos_add m pa pb sum)

theorem ratio_bound (m : Mobile Q e f i) (nx : NormGraph Q e f x n)
    (hn : Origin Q n ∨ Positive Q e n) : Finite Q e f x := by
  obtain ⟨_,ho⟩ := m.tests.origin
  have p := m.panel.moves
  have one := pos_unit m
  have rep := pos_rep m one
  rcases hn with z|g
  · exact ⟨e,one,n,e,nx,rep,p.commute ho (p.plus_zero (.inl rfl) z)⟩
  obtain ⟨_,sum⟩ := p.sum_exists ho (norm_output nx) (.inl rfl)
  exact ⟨_,pos_add m g one sum,n,e,nx,rep,sum⟩

#print axioms mate_factor
#print axioms ratio_sum
#print axioms ratio_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
