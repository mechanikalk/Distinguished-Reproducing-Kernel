import NativeBasisBase

/-! A pair of drawn integer expressions represents its real part plus
the chosen imaginary unit times its second part. All operations here
use the scalar pencil, including the sign from the opposite pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Radial Numeral Times Plus Inverse Opposite)
open PencilMoves (zero_axis product_axis cancel_factor)
open CodeDraw (denominator)
variable {X : Type} {Q : X → X → Prop} {e f i a b c x y z u v w s d j k m l o : X}
variable {A B C D N : IntegerTerm} {U V W : GaussianCode}

namespace Sound

def Pair (Q : X → X → Prop) (e f i : X) (A B : IntegerTerm) (x : X) :=
  ∃ a b c, A.Draw Q e f a ∧ B.Draw Q e f b ∧ Times Q e f i b c ∧ Plus Q e f a c x

theorem Pair.axis (g : Pair Q e f i A B x) : Radial Q e x := by
  obtain ⟨_,_,_,_,_,_,s⟩ := g
  exact s.1

theorem second_axis (m : Times Q e f x y z) : Radial Q e y := by
  obtain ⟨_,_,_,g,_⟩ := m
  exact g.2.1

variable (h : Basic Q e f i)
include h

theorem Pair.equal (g : Pair Q e f i A B x) (k : Pair Q e f i C D y)
    (ac : IntegerTerm.Equal Q e f A C) (bd : IntegerTerm.Equal Q e f B D) : x=y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ha,hb,m,s⟩ := g
  obtain ⟨_,_,_,hc,hd,n,v⟩ := k
  obtain ⟨_,la,lc⟩ := ac
  obtain ⟨_,lb,ld⟩ := bd
  obtain rfl := (h.int_single ha la).trans (h.int_single lc hc)
  obtain rfl := (h.int_single hb lb).trans (h.int_single ld hd)
  obtain rfl := (p.full_rays r t).single m n
  exact p.single ho s v

theorem Pair.add (g : Pair Q e f i A B x) (k : Pair Q e f i C D y) (s : Plus Q e f x y z) :
    Pair Q e f i (.add A C) (.add B D) z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,_,_,ha,hb,ib,ax⟩ := g
  obtain ⟨_,_,_,hc,hd,id',cy⟩ := k
  have rc := ((p.vertical ho).mpr cy).axes.1
  obtain ⟨_,ac⟩ := p.sum_exists ho ((p.vertical ho).mpr ax).axes.1 rc
  obtain ⟨_,bd⟩ := p.sum_exists ho (second_axis ib) (second_axis id')
  obtain ⟨_,im⟩ := p.product_exists r t ci.1 bd.1
  have sm := p.left_dist r t h.no_box bd ib id' im
  obtain ⟨_,bc⟩ := p.sum_exists ho (product_axis ib) rc
  obtain ⟨_,xc⟩ := p.sum_exists ho ax.1 rc
  have abc := p.regroup r t h.no_box ax bc xc
  have bac := p.regroup r t h.no_box bc (p.commute ho ac) (p.commute ho abc)
  have dxc := p.regroup r t h.no_box (p.commute ho cy) (p.commute ho xc) (p.commute ho s)
  exact ⟨_,_,_,⟨_,ha,_,hc,ac⟩,⟨_,hb,_,hd,bd⟩,im,
    p.regroup r t h.no_box (p.commute ho bac) sm (p.commute ho dxc)⟩

theorem Pair.scale (g : Pair Q e f i A B x) (k : N.Draw Q e f y) (m : Times Q e f x y z) :
    Pair Q e f i (.mul A N) (.mul B N) z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,_,_,ha,hb,ib,ax⟩ := g
  have ry := second_axis m
  obtain ⟨_,ay⟩ := p.product_exists r t ((p.vertical ho).mpr ax).axes.1 ry
  obtain ⟨_,yb⟩ := p.product_exists r t (second_axis ib) ry
  obtain ⟨_,cy⟩ := p.product_exists r t (product_axis ib) ry
  obtain ⟨_,im⟩ := p.product_exists r t ci.1 (product_axis yb)
  exact ⟨_,_,_,⟨_,ha,_,k,ay⟩,⟨_,hb,_,k,yb⟩,
    (p.mul_assoc r t h.no_box ib yb cy im).symm ▸ im,
    p.right_dist r t h.no_box ax ay cy m⟩

theorem Pair.turn (g : Pair Q e f i A B x) (m : Times Q e f i x z) :
    Pair Q e f i (.neg B) A z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,_,_,ha,hb,ib,ax⟩ := g
  obtain ⟨_,ia⟩ := p.product_exists r t ci.1 ((p.vertical ho).mpr ax).axes.1
  obtain ⟨_,mb⟩ := p.product_exists r t (product_axis ii) (second_axis ib)
  obtain ⟨_,ic⟩ := p.product_exists r t ci.1 (product_axis ib)
  have nb := p.neg_one_mul r t h.no_box opp mb
  have eq := p.mul_assoc r t h.no_box ii ib mb ic
  exact ⟨_,_,_,⟨_,hb,nb⟩,ha,ia,p.commute ho (p.left_dist r t h.no_box ax ia (eq.symm ▸ ic) m)⟩

theorem Pair.neg (g : Pair Q e f i A B x) (m : Opposite Q e f x z) :
    Pair Q e f i (.neg A) (.neg B) z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,ix⟩ := p.product_exists r t ci.1 g.axis
  obtain ⟨_,ic⟩ := p.product_exists r t ci.1 (product_axis ix)
  obtain ⟨_,mx⟩ := p.product_exists r t (product_axis ii) g.axis
  have eq := p.mul_assoc r t h.no_box ii ix mx ic
  obtain rfl := h.opposite_single (p.neg_one_mul r t h.no_box opp mx) m
  exact (g.turn h ix).turn h (eq.symm ▸ ic)

theorem Pair.mul (g : Pair Q e f i A B x) (k : Pair Q e f i C D y) (m : Times Q e f x y z) :
    Pair Q e f i (.sub (.mul A C) (.mul B D)) (.add (.mul A D) (.mul B C)) z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,hc,hd,id',cy⟩ := k
  obtain ⟨_,xc⟩ := p.product_exists r t g.axis ((p.vertical ho).mpr cy).axes.1
  obtain ⟨_,xd⟩ := p.product_exists r t g.axis (second_axis id')
  obtain ⟨_,xi⟩ := p.product_exists r t g.axis (product_axis id')
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,iz⟩ := p.product_exists r t ci.1 (product_axis xd)
  have eq := p.mul_assoc r t h.no_box id' (h.drawing_comm xd) (h.drawing_comm xi) iz
  have comb := (g.scale h hc xc).add h ((g.scale h hd xd).turn h (eq.symm ▸ iz))
    (p.left_dist r t h.no_box cy xc xi m)
  obtain ⟨_,_,_,⟨_,ac,_,⟨_,bd,_,oz,neg⟩,sum⟩,⟨_,bc,_,ad,tot⟩,im,out⟩ := comb
  have diff := p.regroup r t h.no_box neg (p.commute ho sum)
    (p.commute ho (p.plus_zero ((p.vertical ho).mpr sum).axes.1 oz))
  exact ⟨_,_,_,⟨_,ac,_,bd,diff⟩,⟨_,ad,_,bc,p.commute ho tot⟩,im,out⟩

#print axioms Pair.equal
#print axioms Pair.neg
#print axioms Pair.mul
end Sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
