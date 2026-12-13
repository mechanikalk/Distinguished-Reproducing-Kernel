import NativeBasisControl
import NativeBasisCircle
import NativeBasisSquares

/-! A returning successor would put the origin in every positive ball
about the unit. The slice test separates the two even on a constant run. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark)
open Flow (Ball SquareNorm)

def Still (Q : X → X → Prop) (e o j x : X) := Mark Q e j ∧ x=o

def Separated (Q : X → X → Prop) (e : X) :=
  ∀ o, Origin Q o → ¬ Flow.End Q e (Still Q e o) e

theorem steady (mj : Mark Q e j) (o : X) :
    Projective.RecGraph Q e o (fun _ a b => a=b) j o :=
  mj.induction (fun t => Projective.RecGraph Q e o (fun _ a b => a=b) t o)
    (fun _ h => .zero h) (fun _ _ _ g step => g.next step rfl)

theorem still_live (Q : X → X → Prop) (e o : X) : Live Q e (Still Q e o) := by
  refine ⟨X,o,fun x => x,fun _ => o,?_⟩
  intro j mj x
  exact ⟨fun g => ⟨o,steady mj o,g.2.symm⟩,fun ⟨_,_,eq⟩ => ⟨mj,eq.symm⟩⟩

namespace Turning
variable (h : Turning Q e f i)
include h

theorem norm (g : NormGraph Q e f x a) : SquareNorm Q e x a := by
  obtain ⟨_,c,t⟩ := g
  exact ⟨_,(h.panel.star_iff _ _).mpr c,(h.panel.times_iff _ _ _).mpr t⟩

theorem square_sum (ma : Mark Q e a) (mb : Mark Q e b) (aa : Times Q e f a a u)
    (bb : Times Q e f b b v) (add : Plus Q e f u v w) : ∃ x, SquareNorm Q e x w := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,ib⟩ := p.product_exists r t ci.1 mb.radial
  obtain ⟨_,sum⟩ := p.sum_exists ho ma.radial (product_axis ib)
  exact ⟨_,h.norm (h.imag_norm (h.panel.mark_fixed ma) (h.panel.mark_fixed mb) ib sum aa bb add)⟩

theorem cyclic_ball (ho : Origin Q o) (mj : Mark Q e j) (last : Projective.plus Q e j e o)
    (pos : Flow.Positive Q e t) : Ball Q e o e t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,mu,add⟩ := cyclic_gap h.panel ho mj last pos
  obtain ⟨_,_,_,_,ma,mb,aa,bb,s⟩ := cyclic_squares h.panel ho mj last mu
  obtain ⟨_,sq⟩ := h.square_sum ma mb aa bb s
  have neg := (h.panel.plus_iff _ _ _).mp last
  have rev := p.commute ho neg
  obtain ⟨_,jj⟩ := p.product_exists r pr mj.radial mj.radial
  have sum := p.left_dist r pr h.no_box rev (p.times_one r mj.radial) jj (h.times_zero mj.radial ho)
  have eq := p.cancel ho sum neg
  exact .inr ⟨j,e,_,_,(h.panel.plus_iff _ _ _).mpr rev,
    h.norm ⟨_,h.panel.mark_fixed mj,eq ▸ jj⟩,sq,(h.panel.plus_iff _ _ _).mpr add⟩

theorem fresh (apart : Separated Q e) : NoReturn Q e := by
  intro j o mj last ho
  apply apart o ho
  intro t pos
  exact ⟨o,.zero ho,fun _ _ _ _ g => g.2.symm ▸ h.cyclic_ball ho mj last pos⟩

theorem still_printed (ho : Origin Q o) : Flow.Printed Q e i (Still Q e o) := by
  refine ⟨X,o,fun x => x,fun _ => .zero,?_⟩
  intro j x
  exact ⟨fun g => ⟨o,steady g.1 o,show Origin Q x from g.2.symm ▸ ho⟩,
    fun ⟨_,recg,hx⟩ => ⟨recg.mark,h.panel.moves.zero_unique hx ho⟩⟩

theorem still_fast (ho : Origin Q o) : Flow.FastGraph Q e (Still Q e o) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have oe := (h.panel.plus_iff _ _ _).mpr (p.commute ho (p.plus_zero (.inl rfl) ho))
  have me : Mark Q e e := (Mark.zero ho).step oe
  have nz := p.unit_from_reflection r
  have unit : Flow.Positive Q e e :=
    ⟨e,e,⟨me,nz⟩,⟨me,nz⟩,(h.panel.times_iff _ _ _).mpr (p.one_times me.radial)⟩
  rintro j _ _ _ _ _ _ _ x y ⟨_,hx⟩ ⟨_,hy⟩ k plus
  subst x y
  exact ⟨o,o,o,e,(h.panel.plus_iff _ _ _).mpr (p.plus_zero (zero_axis ho) ho),
    h.norm ⟨_,h.panel.mark_fixed (.zero ho),h.times_zero (zero_axis ho) ho⟩,
    (h.panel.times_iff _ _ _).mpr (h.drawing_comm (h.times_zero plus.2.2.1 ho)),unit,oe⟩

theorem separated (l : SelectedLimits Q e f i) : Separated Q e := by
  intro o ho endp
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have zero : Control Q e i (fun _ a => a=o) o := .inr ⟨.inl ho,fun _ _ _ => Iff.rfl⟩
  have one : Control Q e i (fun _ a => a=e) e := .inr ⟨.inr rfl,fun _ _ _ => Iff.rfl⟩
  have bad : Control Q e i (Still Q e o) e :=
    .inl ⟨⟨h.still_printed ho,h.still_fast ho,endp⟩,still_live Q e o⟩
  have oo := p.plus_zero (zero_axis ho) ho
  have final : Slice Q e f o o e e o e := by
    apply l.closed (identityRelabel Q) rfl zero zero one one zero bad
    intro j mj
    exact ⟨o,o,e,e,o,o,rfl,rfl,rfl,rfl,rfl,⟨mj,rfl⟩,
      h.panel.slice.mpr ⟨p.conj_unit r,p.times_one r (zero_axis ho),oo⟩⟩
  exact p.unit_from_reflection r (p.single ho oo (h.panel.slice.mp final).2.2 ▸ ho)

theorem basic (l : SelectedLimits Q e f i) : Basic Q e f i :=
  ⟨h.panel,h.fresh (h.separated l),h.turn⟩

end Turning
#print axioms Turning.cyclic_ball
#print axioms Turning.fresh
#print axioms Turning.basic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
