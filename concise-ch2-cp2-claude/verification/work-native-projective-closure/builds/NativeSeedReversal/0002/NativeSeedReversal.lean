import NativeFrameSolution

/-! A comparison on the single marked row suffices to commute products.
The two incidence tests have opposite orders of multiplication with a
common extra summand. All the hypotheses are finite incidence diagrams
or quantified laws on them. No limit or code condition occurs here. -/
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


structure Panel (Q : X → X → Prop) (e f i : X) : Prop where
  no_box : ¬ Box Q
  moves : PencilMoves Q e f
  reflection : Reflection Q e f i
  projection : Projection Q e f

def Exchange (Q : X → X → Prop) (e f : X) :=
  ∀ {x y a}, Grid Q e f a e y → Q x y → Q y x

structure ReciprocalPanel (Q : X → X → Prop) (e f i : X) : Prop extends Panel Q e f i where
  exchange : Exchange Q e f

theorem panel_of_three (h : Three Q e f i) : ReciprocalPanel Q e f i :=
  ⟨⟨h.no_box,h.ground.2.moves,h.ground.2.reflection,h.ground.2.projection⟩,
    fun _ hit => (h.symmetric _ _).mp hit⟩

namespace Panel
variable (h : Panel Q e f i)
include h

theorem edge (v : Pairing Q e f x y z) : Q x y ↔ Opposite Q e f e z :=
  h.moves.edge_pairing h.reflection h.projection h.no_box v

theorem commute (swap : Exchange Q e f) (xy : Times Q e f x y z) : Times Q e f y x z := by
  obtain ⟨_,p,r,pr⟩ := id h
  obtain ⟨o,ho⟩ := r.origin
  have rx : Radial Q e x := by obtain ⟨_,_,g,_⟩ := xy; exact g.1
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := xy; exact g.2.1
  have re : Radial Q e e := .inl rfl
  obtain ⟨m,minus⟩ := p.solve ho re (zero_axis ho)
  obtain ⟨b,add⟩ := p.solve ho (product_axis xy) ((p.vertical ho).mpr minus).axes.2.1
  have rb := ((p.vertical ho).mpr add).axes.2.1
  obtain ⟨u,cx⟩ := p.conjugate_exists r rx
  obtain ⟨v,cy⟩ := p.conjugate_exists r ry
  obtain ⟨w,cb⟩ := p.conjugate_exists r rb
  obtain ⟨a,ga⟩ := p.make x b rx rb
  obtain ⟨k,gk⟩ := p.make v e cy.2.1 re
  have straight : Pairing Q e f a k m :=
    ⟨_,_,_,_,_,_,_,_,ga,gk,p.conj_involutive r pr h.no_box cy,p.conj_unit r,
      xy,p.times_one r rb,add⟩
  have rev := swap gk ((h.edge straight).mpr ⟨o,ho,minus⟩)
  obtain ⟨s,yx⟩ := p.product_exists r pr ry rx
  obtain ⟨t,cs⟩ := p.conjugate_exists r (product_axis yx)
  obtain ⟨l,second⟩ := p.sum_exists ho (product_axis yx) rb
  obtain ⟨d,cd⟩ := p.conjugate_exists r second.1
  have flipped : Pairing Q e f k a d :=
    ⟨_,_,_,_,_,_,_,_,gk,ga,cx,cb,(p.conj_times r cy cx cs).mp yx,
      p.one_times cb.2.1,(p.conj_plus r cs cb cd).mp second⟩
  obtain ⟨_,ht,sum⟩ := (p.conj_opposite r (p.conj_unit r) cd).mpr ((h.edge flipped).mp rev)
  have lm := p.cancel ho (p.zero_unique ht ho ▸ sum) minus
  exact p.cancel ho (p.commute ho (lm ▸ second)) (p.commute ho add) ▸ yx

theorem hermitian (swap : Exchange Q e f) (v : Pairing Q e f x y z) (cz : Conjugate Q e f z w) :
    Pairing Q e f y x w := by
  obtain ⟨_,p,r,pr⟩ := id h
  obtain ⟨a,b,_,_,_,_,_,_,gx,gy,cc,cd,u,v,add⟩ := v
  obtain ⟨_,ca⟩ := p.conjugate_exists r gx.1
  obtain ⟨_,cb⟩ := p.conjugate_exists r gx.2.1
  obtain ⟨_,cu⟩ := p.conjugate_exists r (product_axis u)
  obtain ⟨_,cv⟩ := p.conjugate_exists r (product_axis v)
  have ac := (p.conj_times r ca (p.conj_involutive r pr h.no_box cc) cu).mp u
  have bd := (p.conj_times r cb (p.conj_involutive r pr h.no_box cd) cv).mp v
  exact ⟨_,_,_,_,_,_,_,_,gy,gx,ca,cb,h.commute swap ac,h.commute swap bd,
    (p.conj_plus r cu cv cz).mp add⟩

theorem reciprocal_iff : Exchange Q e f ↔ ∀ x y, Q x y ↔ Q y x := by
  have flip (s : Exchange Q e f) (a b : X) (hit : Q a b) : Q b a := by
    obtain ⟨_,p,r,pr⟩ := id h
    obtain ⟨_,pair⟩ := p.pairing_exists r pr a b
    obtain ⟨_,c⟩ := p.conjugate_exists r (PencilMoves.gram_axis pair)
    exact (h.edge (h.hermitian s pair c)).mpr
      ((p.conj_opposite r (p.conj_unit r) c).mp ((h.edge pair).mp hit))
  exact ⟨fun s a b => ⟨flip s a b,flip s b a⟩,fun eq {_ _ _} _ => (eq _ _).mp⟩
end Panel

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem symmetric (x y : X) : Q x y ↔ Q y x :=
  (h.toPanel.reciprocal_iff.mp h.exchange) x y

theorem drawing_comm (xy : Times Q e f x y z) : Times Q e f y x z :=
  h.toPanel.commute h.exchange xy

theorem drawing_arithmetic : ArithmeticLaws Q e f :=
  h.moves.arithmetic h.reflection h.projection h.no_box h.drawing_comm

theorem hermitian (v : Pairing Q e f x y z) (cz : Conjugate Q e f z w) :
    Pairing Q e f y x w := h.toPanel.hermitian h.exchange v cz

end ReciprocalPanel

#print axioms Panel.commute
#print axioms Panel.reciprocal_iff
#print axioms ReciprocalPanel.drawing_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
