import NativeBasisBase

/-! On a cycle of marked points, every mark is a sum of two marked
squares. A finite test supplies a pair or a genuine gap. In the latter
case, folding squares about the target injects the cycle into itself
while missing the target. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (zero_axis product_axis cancel_factor)
open Projective (Mark plus)
variable {X : Type} {Q : X → X → Prop} {e f i o j t x y z : X}

private def Hits (Q : X → X → Prop) (e f t x y : X) :=
  ∃ u v, Times Q e f x x u ∧ Times Q e f y y v ∧ Plus Q e f u v t

private theorem test_squares (h : ReciprocalPanel Q e f i) (ho : Origin Q o)
    (mt : Mark Q e t) (mx : Mark Q e x) (my : Mark Q e y) :
    Hits Q e f t x y ∨ ¬ Hits Q e f t x y := by
  obtain ⟨_,p,r,s⟩ := h.toPanel
  obtain ⟨u,xx⟩ := p.product_exists r s mx.radial mx.radial
  obtain ⟨v,yy⟩ := p.product_exists r s my.radial my.radial
  obtain ⟨w,sum⟩ := p.sum_exists ho (product_axis xx) (product_axis yy)
  rcases p.axis_split r sum.1 mt.radial with eq|ne
  · exact .inl ⟨u,v,xx,yy,eq ▸ sum⟩
  right
  rintro ⟨_,_,a,b,add⟩
  obtain rfl := (p.full_rays r s).single xx a
  obtain rfl := (p.full_rays r s).single yy b
  exact ne (p.single ho sum add)

private theorem fold_total (h : ReciprocalPanel Q e f i) (ho : Origin Q o)
    (mj : Mark Q e j) (last : plus Q e j e o) (mt : Mark Q e t)
    {C : X → Prop} (sign : SignSplit Q e C) (mx : Mark Q e x) :
    ∃ z, Mark Q e z ∧ Fold Q e f t C x z := by
  obtain ⟨_,_,sq,_⟩ := h.ring.times _ _ mx.radial mx.radial
  have ms := h.mark_mul mx mx sq
  have xx := (h.times_iff _ _ _).mp sq
  rcases sign.1 x mx with cx|nx
  · exact ⟨_,ms,.inl ⟨cx,xx⟩⟩
  obtain ⟨_,rn,opp,_⟩ := h.ring.opposite _ ms.radial
  obtain ⟨_,_,sub,_⟩ := h.ring.plus _ _ mt.radial rn
  have sum := (h.ring.subtract _ _ _ _ mt.radial ms.radial opp).mpr sub
  exact ⟨_,h.mark_add mt (h.mark_neg ho mj last ms opp) sub,
    .inr ⟨nx,_,xx,(h.plus_iff _ _ _).mp sum⟩⟩

private theorem fold_injective (h : ReciprocalPanel Q e f i) (ho : Origin Q o)
    {C : X → Prop} (sign : SignSplit Q e C)
    (gap : ∀ x y, Mark Q e x → Mark Q e y → ¬ Hits Q e f t x y)
    (mx : Mark Q e x) (my : Mark Q e y) (l : Fold Q e f t C x z) (r : Fold Q e f t C y z) :
    x=y := by
  obtain ⟨_,p,k,_⟩ := h.toPanel
  rcases p.axis_split k mx.radial my.radial with eq|ne
  · exact eq
  have apart {u} (xx : Times Q e f x x u) (yy : Times Q e f y y u) : C x ↔ ¬ C y :=
    sign.2 _ _ mx my ne ((h.same_square_sign mx.radial my.radial xx yy).resolve_left ne)
  exfalso
  rcases l with ⟨cx,xx⟩|⟨nx,_,xx,s⟩ <;> rcases r with ⟨cy,yy⟩|⟨ny,_,yy,u⟩
  · exact (apart xx yy).mp cx cy
  · exact gap _ _ my mx ⟨_,_,yy,xx,u⟩
  · exact gap _ _ mx my ⟨_,_,xx,yy,s⟩
  · obtain rfl := p.cancel ho (p.commute ho s) (p.commute ho u)
    exact nx ((apart xx yy).mpr ny)

theorem cyclic_squares (p : ReciprocalPanel Q e f i) (ho : Origin Q o)
    (mj : Projective.Mark Q e j) (last : Projective.plus Q e j e o)
    (mt : Projective.Mark Q e t) :
    ∃ a b u v, Projective.Mark Q e a ∧ Projective.Mark Q e b ∧
      Times Q e f a a u ∧ Times Q e f b b v ∧ Plus Q e f u v t := by
  obtain ⟨S,fin,all⟩ := p.finite_marks ho mj last
  let P := fun a => ∃ b, S b ∧ Hits Q e f t a b
  have decideP (a) (sa : S a) : P a ∨ ¬ P a := by
    rcases fin.find (Hits Q e f t a)
      (fun b sb => test_squares p ho mt ((all a).mp sa) ((all b).mp sb)) with g|none
    · exact .inl g
    · exact .inr fun ⟨b,sb,k⟩ => none b sb k
  rcases fin.find P decideP with ⟨a,sa,b,sb,u,v,xx,yy,sum⟩|none
  · exact ⟨a,b,u,v,(all a).mp sa,(all b).mp sb,xx,yy,sum⟩
  have gap (a b) (ma : Mark Q e a) (mb : Mark Q e b) : ¬ Hits Q e f t a b :=
    fun g => none a ((all a).mpr ma) ⟨b,(all b).mpr mb,g⟩
  obtain ⟨C,sign,co⟩ := p.signs ho fin all
  have total (x) (sx : S x) : ∃ y, S y ∧ Fold Q e f t C x y := by
    obtain ⟨_,my,u⟩ := fold_total p ho mj last mt sign ((all _).mp sx)
    exact ⟨_,(all _).mpr my,u⟩
  have hit := fin.onto (Fold Q e f t C) total
    (fun _ _ _ sx sy => fold_injective p ho sign gap ((all _).mp sx) ((all _).mp sy))
  obtain ⟨x,sx,tx⟩ := hit t ((all _).mpr mt)
  have mx := (all _).mp sx
  rcases tx with ⟨_,xx⟩|⟨nx,_,xx,s⟩
  · exact ⟨x,o,t,o,mx,Mark.zero ho,xx,p.mul_zero (zero_axis ho) ho,p.moves.plus_zero mt.radial ho⟩
  have eq := p.moves.cancel ho (p.moves.commute ho s) (p.moves.plus_zero s.1 ho)
  exfalso
  rcases p.moves.origin_split p.reflection mx.radial with hx|nz
  · exact nx (p.moves.zero_unique ho hx ▸ co)
  · have xo := cancel_factor (p.moves.full_rays p.reflection p.projection) nz
      (eq ▸ xx) (p.mul_zero mx.radial ho)
    exact nx (xo.symm ▸ co)

#print axioms cyclic_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
