import NativePolarInner
import NativePolarImaginary
import NativePolarDouble
import NativePolarArithmeticDirect

/-! The same finite readings converge to an inner image of their
limit. Transport only the witnesses at each sample, so no sequence
of selected products or transformed witnesses is required. Separation
fixes the limit and the opposite endpoint of each radial edge follows
from cancellation. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite)
open PencilMoves (product_axis drawn_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i u x y z a b o : X} {c : GaussianCode}

namespace InnerTest
variable (g : InnerTest Q e f i u)
include g

private theorem norm (hx : Inner Q e f u x y) (h : NormGraph Q e f x a) :
    ∃ b, Inner Q e f u a b ∧ NormGraph Q e f y b := by
  obtain ⟨_,ha,t⟩ := h
  obtain ⟨_,hb⟩ := g.moves.conjugate_exists g.mirror hx.axes.2
  obtain ⟨_,s⟩ := g.moves.product_exists g.mirror g.project hb.2.1 hb.1
  exact ⟨_,g.mul (g.star hx ha hb) hx t s,_,hb,s⟩

theorem within (hx : Inner Q e f u x x) (hy : Inner Q e f u y z)
    (hw : PointWithin Q e f i x y c) : PointWithin Q e f i x z c := by
  obtain ⟨d,a,w,b,t,hd,ha,hb,hs,ht⟩ := hw
  obtain ⟨_,ho⟩ := g.mirror.origin
  obtain ⟨j,hj⟩ := g.total ((pencil_axis ha))
  obtain ⟨_,hj'⟩ := g.moves.sum_exists ho hy.axes.2 hj.axes.2
  have diff := g.single (g.add hy hj hd hj') hx
  obtain ⟨_,am,an⟩ := g.norm hj ha
  obtain ⟨v,hv⟩ := g.total (pencil_axis hb)
  obtain ⟨_,bm,bn⟩ := g.norm hv hb
  obtain ⟨_,ts⟩ := g.moves.sum_exists ho am.axes.2 bm.axes.2
  have fix : Drawn Q e f i t := by obtain ⟨k,_,h⟩ := ht; exact ⟨k,h⟩
  have eq := g.single (g.add am bm hs ts) (g.fixed fix)
  exact ⟨j,_,v,_,t,diff ▸ hj',an,bn,eq ▸ ts,ht⟩
where
  pencil_axis {x a : X} (h : NormGraph Q e f x a) : Radial Q e x := by
    obtain ⟨_,h,_⟩ := h
    exact h.1

variable (h : LocalBook.Three Q e f i)
include h

private theorem rapid_zero (ho : Origin Q o) : PointRapid Q e f i (fun _ => o) := by
  have t := g.moves.times_one g.mirror (zero_axis ho)
  have he := g.moves.commute ho (g.moves.plus_zero (.inl rfl) ho)
  have hz : IntegerTerm.Equal Q e f (.mul (.lit 0) .one)
      (.mul (.nat 0) (.add (.nat 0) .one)) :=
    ⟨o,⟨o,ho,e,rfl,t⟩,o,ho,e,⟨o,ho,e,rfl,he⟩,t⟩
  exact ⟨fun _ => ⟨0,0,0⟩,fun _ => ⟨.zero,⟨hz,hz⟩,ho⟩,fun n _ _ _ _ => h.self_near _ n⟩

theorem reached (hx : Radial Q e x) (w : PointReached Q e f i x) : Inner Q e f u x x := by
  obtain ⟨y,hy⟩ := g.total hx
  obtain ⟨a,ha⟩ := w
  have fixed (n : Nat) : Inner Q e f u (a n) (a n) := by
    obtain ⟨_,hs,_⟩ := ha.1
    obtain ⟨t,_,ht⟩ := hs n
    exact g.fixed ⟨t,ht⟩
  have ht : PointTends Q e f i a y := by
    intro k hk
    obtain ⟨m,hm⟩ := ha.2 k hk
    refine ⟨m,fun n hn => ?_⟩
    rcases hm n hn with eq|near
    · exact .inl (g.single (fixed n) (eq.symm ▸ hy))
    · exact .inr (g.within (fixed n) hy near)
  obtain ⟨_,ho⟩ := g.mirror.origin
  have eq := (h.ground.2.sparse.separate g.moves ho (g.rapid_zero h ho) ha ht
    (fun n => (fixed n).axes.1)).2
  exact eq.symm ▸ hy

theorem all_fixed (hx : Radial Q e x) : Inner Q e f u x x := by
  obtain ⟨y,hy⟩ := g.total hx
  suffices y=x from this ▸ hy
  apply g.moves.axis_stable g.mirror hy.axes.2 hx
  intro diff
  have xn : ¬ Origin Q x := fun ho => diff (g.single hy (g.zero ho))
  obtain ⟨a,ar,edge⟩ := g.moves.radial_hit g.mirror g.project hx xn
  rcases h.ground.2.sparse.hit _ _ hx ar edge with hit|hit
  · exact diff (g.single hy (g.reached h hx hit))
  obtain ⟨_,hc⟩ := g.moves.conjugate_exists g.mirror ar
  obtain ⟨j,t,opp⟩ := (hc.2.2 x hx).mp edge
  obtain ⟨_,s⟩ := g.moves.product_exists g.mirror g.project hy.axes.2 hc.2.1
  have fa := g.star (g.reached h ar hit) hc hc
  have eq := g.single (g.mul hy fa t s) (g.fixed ⟨.neg .one,e,rfl,opp⟩)
  have jn : ¬ Origin Q j := by
    intro hz
    obtain ⟨_,ho,hs⟩ := opp
    exact g.moves.unit_from_reflection g.mirror (g.moves.single ho hs
      (g.moves.plus_zero (.inl rfl) hz) ▸ ho)
  exact diff (g.moves.right_cancel g.mirror g.project g.no_box
    (g.moves.factors_nonzero g.mirror g.project t jn).2 (eq ▸ s) t)

theorem central (t : Times Q e f u x z) : Times Q e f x u z := by
  have xr : Radial Q e x := by obtain ⟨_,_,_,k,_⟩ := t; exact k.2.1
  obtain ⟨_,v,w⟩ := g.all_fixed h xr
  exact (g.moves.full_rays g.mirror g.project).single w t ▸ v

end InnerTest

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem imag_nonzero : ¬ Origin Q i := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,⟨_,ho,hs⟩,t⟩ := h.square
  exact (p.factors_nonzero r pr t (fun hz => p.unit_from_reflection r
    (p.single ho hs (p.plus_zero (.inl rfl) hz) ▸ ho))).1

theorem two_nonzero (hs : Plus Q e f e e x) : ¬ Origin Q x := by
  intro hx
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have er : Radial Q e e := .inl rfl
  have xe := p.commute hx (p.plus_zero er hx)
  have den : IntegerTerm.Draw Q e f (.add (.nat 1) .one) x := ⟨e,⟨x,hx,xe⟩,e,rfl,hs⟩
  have z := p.times_one r (zero_axis hx)
  have xx : Times Q e f x x x :=
    ⟨x,e,p.on_axis (zero_axis hx) hx,p.on_axis er hx,zero_axis hx⟩
  have ex : Times Q e f e x x := ⟨e,e,p.on_axis er hx,p.on_axis er hx,er⟩
  let c : GaussianCode := ⟨0,0,1⟩
  have test : IntegerTerm.Equal Q e f (.mul (.lit 0) .one) (.mul (.nat 0) (PointCode.den c)) :=
    ⟨x,⟨x,hx,e,rfl,z⟩,x,hx,x,den,xx⟩
  have a : PointEncoded Q e f i c x := ⟨.zero,⟨test,test⟩,hx⟩
  have b : PointEncoded Q e f i c e :=
    ⟨.one,⟨⟨x,⟨x,hx,e,rfl,z⟩,e,rfl,x,den,ex⟩,test⟩,rfl⟩
  exact p.unit_from_reflection r (h.code_unique a b ▸ hx)

theorem imag_central (t : Times Q e f i x z) : Times Q e f x i z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,ii⟩ := p.product_exists r pr ir ir
  have sign : ∃ v, Conjugate Q e f i v ∧ (v=i ∨ Opposite Q e f i v) := by
    have o := r.origin
    obtain ⟨g,ge,_,opp,test⟩ := r
    exact ⟨_,(Reflection.graph p.grid o p.make g ge test i _).mpr ⟨ir,rfl⟩,.inr opp⟩
  have test : InnerTest Q e f i i := ⟨p,r,pr,h.no_box,ir,h.imag_nonzero,sign,_,ii,ii⟩
  exact test.central h t

theorem fixed_central (hx : Conjugate Q e f x x) (t : Times Q e f x y z) :
    Times Q e f y x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have yr : Radial Q e y := by obtain ⟨_,_,_,k,_⟩ := t; exact k.2.1
  obtain ⟨w,s⟩ := p.product_exists r pr yr hx.1
  suffices w=z from this ▸ s
  apply p.axis_stable r (product_axis s) (product_axis t)
  intro diff
  have nz : ¬ Origin Q x := by
    intro ho
    have wz : Origin Q w := fun j hit => (p.factors_nonzero r pr s (fun g => g j hit)).2 ho
    have zz : Origin Q z := fun j hit => (p.factors_nonzero r pr t (fun g => g j hit)).1 ho
    exact diff (p.zero_unique wz zz)
  obtain ⟨_,ix⟩ := p.product_exists r pr (drawn_axis r ⟨.imag,(rfl : i=i)⟩) hx.1
  have test : InnerTest Q e f i x :=
    ⟨p,r,pr,h.no_box,hx.1,nz,⟨x,hx,.inl rfl⟩,_,ix,h.imag_central ix⟩
  exact diff ((p.full_rays r pr).single s (test.central h t))

theorem drawing_comm (t : Times Q e f x y z) : Times Q e f y x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact p.double_commute r pr h.no_box h.imag_central h.fixed_central h.imag_nonzero
    h.two_nonzero t

theorem drawing_arithmetic : ArithmeticLaws Q e f := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact p.arithmetic r pr h.no_box h.drawing_comm

#print axioms InnerTest.within
#print axioms InnerTest.reached
#print axioms InnerTest.all_fixed
#print axioms imag_nonzero
#print axioms two_nonzero
#print axioms imag_central
#print axioms fixed_central
#print axioms drawing_comm
#print axioms drawing_arithmetic
end LocalBook.Three
end Concise.NativeIncidenceDiagram
