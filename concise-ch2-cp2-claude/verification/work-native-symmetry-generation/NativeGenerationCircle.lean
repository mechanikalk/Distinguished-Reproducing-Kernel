import NativeGenerationTriangle

/-! Test two opposite endpoints at once. At unit radius the reading
of a chord is one half exactly when the norm of one plus its pairing
is two. Agreement at both endpoints fixes the norm of that pairing. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}
variable {h n : X} (m : Mobile Q e f i)
include m

theorem half_test (ch : Flow.Channel Q e A) (two : Plus Q e f e e t)
    (th : Times Q e f t h e) (hh : Plus Q e f h h e)
    (xx : Pairing Q e f x x e) (yy : Pairing Q e f y y e) (xy : Pairing Q e f x y a)
    (ca : Conjugate Q e f a b) (ab : Times Q e f a b c)
    (sum : Plus Q e f a b s) (es : Plus Q e f e s w) :
    A x y h ↔ Plus Q e f w c t := by
  have p := m.panel
  obtain ⟨_,l,g,u⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,_,path⟩ := Flow.available p m.bootstrap.clean x y
  have z := (p.metric_iff _ _ _ _ _).mp path
  apply (channel_half m ch hh z).trans
  obtain ⟨d,⟨_,fx,_,fy,tt⟩,_,dr,_,⟨_,pair,add⟩,_,star,_,prod,cr,_⟩ := z
  have formx : SignedForm Q e f true x x t := ⟨_,xx,two⟩
  have formy : SignedForm Q e f true y y t := ⟨_,yy,two⟩
  have td : Times Q e f t t d := by
    rw [l.form_unique g u fx formx,l.form_unique g u fy formy] at tt
    exact tt
  obtain rfl := l.pairing_unique g u pair xy
  have other := (l.conj_plus g (l.conj_unit g) ca star).mp add
  have more := Gap.expand p add other sum ab prod es
  apply (half_division p td th dr cr).trans
  exact ⟨fun eq => eq ▸ more,l.single ho more⟩

theorem opposite_chords (ch : Flow.Channel Q e A) (two : Plus Q e f e e t)
    (th : Times Q e f t h e) (hh : Plus Q e f h h e)
    (xx : Pairing Q e f x x e) (yy : Pairing Q e f y y e) (zz : Pairing Q e f z z e)
    (xy : Pairing Q e f x y a) (xz : Pairing Q e f x z b) (opp : Opposite Q e f a b) :
    A x y h ∧ A x z h ↔ NormGraph Q e f a e ∧ ∃ u, Conjugate Q e f a u ∧ Opposite Q e f a u := by
  have p := m.panel
  obtain ⟨hb,l,g,pr⟩ := p.toPanel
  obtain ⟨o,ho⟩ := g.origin
  obtain ⟨u,ca⟩ := l.conjugate_exists g (PencilMoves.gram_axis xy)
  obtain ⟨v,cb⟩ := l.conjugate_exists g (PencilMoves.gram_axis xz)
  have uv := (l.conj_opposite g ca cb).mp opp
  obtain ⟨c,ac⟩ := l.product_exists g pr ca.1 ca.2.1
  have bc := Direction.opposite_product p opp uv ac
  obtain ⟨r,ar⟩ := l.sum_exists ho ca.1 ca.2.1
  obtain ⟨s,bs⟩ := l.sum_exists ho cb.1 cb.2.1
  obtain ⟨d,ed⟩ := l.sum_exists ho (.inl rfl) ar.1
  obtain ⟨w,ew⟩ := l.sum_exists ho (.inl rfl) bs.1
  have rs := l.opposite_sum g pr hb ar bs opp uv
  apply (and_congr (half_test m ch two th hh xx yy xy ca ac ar ed)
    (half_test m ch two th hh xx zz xz cb bc bs ew)).trans
  constructor
  · rintro ⟨first,second⟩
    have dw := l.cancel ho (l.commute ho first) (l.commute ho second)
    have eq := l.cancel ho ed (dw.symm ▸ ew)
    obtain ⟨_,hz,add⟩ := rs
    have double : Plus Q e f r r o := l.zero_unique hz ho ▸ (eq.symm ▸ add : Plus Q e f r r _)
    obtain ⟨_,prod⟩ := l.product_exists g pr two.1 ar.1
    have together := l.right_dist g pr hb two (l.one_times ar.1) (l.one_times ar.1) prod
    have rt : Times Q e f t r o := l.single ho together double ▸ prod
    have rh : Radial Q e h := by obtain ⟨_,_,_,k,_⟩ := th; exact k.2.1
    have ro := l.undo g pr hb (p.drawing_comm th) rt (p.mul_zero rh ho)
    have de := l.single ho ed (l.plus_zero (.inl rfl) (ro.symm ▸ ho))
    have ce := l.cancel ho (de ▸ first) two
    exact ⟨⟨u,ca,ce ▸ p.drawing_comm ac⟩,u,ca,o,ho,ro ▸ ar⟩
  · rintro ⟨⟨_,star,norm⟩,_,star',neg⟩
    obtain rfl := g.functional l.grid g.origin l.make star ca
    obtain rfl := g.functional l.grid g.origin l.make star' ca
    have ce := (l.full_rays g pr).single ac (p.drawing_comm norm)
    obtain ⟨_,hz,add⟩ := neg
    have hr : Origin Q r := (l.single ho ar add).symm ▸ hz
    obtain ⟨_,hz',add'⟩ := rs
    have hs : Origin Q s := l.single ho add' (l.commute ho (l.plus_zero bs.1 hr)) ▸ hz'
    have de := l.single ho ed (l.plus_zero (.inl rfl) hr)
    have we := l.single ho ew (l.plus_zero (.inl rfl) hs)
    rw [de,we,ce]
    exact ⟨two,two⟩

#print axioms half_test
#print axioms opposite_chords
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
