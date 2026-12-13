import NativeBasisSoundPair
import NativeBasisEncode

/-! The two tests on integer expressions assert equality of the
scaled complex numerators. Cancel the nonzero computed denominator
in the pencil. Inverse expressions use only the test for product one. -/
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

theorem unpack (g : CodeView Q e f i U x) :
    ∃ d s, Numeral Q e f U.den.succ d ∧
      Pair Q e f i (.lit U.re) (.lit U.im) s ∧ Times Q e f d x s := by
  obtain ⟨a,b,d,m,s,ha,hb,hd,ib,sm,prod⟩ := g
  exact ⟨d,s,hd,⟨a,b,m,ha,hb,ib,sm⟩,prod⟩

variable (h : Basic Q e f i)
include h

theorem test (check : PointCode.Test Q e f W A B N) (num : Pair Q e f i A B u)
    (den : N.Draw Q e f d) (nz : ¬ Origin Q d) (dx : Times Q e f d x u) :
    CodeView Q e f i W x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,a,b,v,m,w,ha,hb,hv,ib,sm,_⟩ := draw h W
  have top : Pair Q e f i (.lit W.re) (.lit W.im) w := ⟨a,b,m,ha,hb,ib,sm⟩
  have rd := second_axis (h.drawing_comm dx)
  have rv := numeral_radial hv
  obtain ⟨_,wd⟩ := p.product_exists r t sm.1 rd
  obtain ⟨_,uv⟩ := p.product_exists r t num.axis rv
  have eq := (top.scale h den wd).equal h
    (num.scale h (denominator (c:=W) hv) uv) check.1 check.2
  obtain ⟨_,vx⟩ := p.product_exists r t rv (second_axis dx)
  obtain ⟨_,dvx⟩ := p.product_exists r t rd (product_axis vx)
  have assoc := p.mul_assoc r t h.no_box dx (h.drawing_comm vx) uv dvx
  have last := cancel_factor (p.full_rays r t) nz dvx (h.drawing_comm (eq.trans assoc ▸ wd))
  exact ⟨a,b,v,m,w,ha,hb,hv,ib,sm,last ▸ vx⟩

theorem zero (check : PointCode.Zero Q e f W) (ho : Origin Q o) :
    CodeView Q e f i W o := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  obtain ⟨_,ci,_⟩ := h.imag_unit
  exact test h check ⟨o,o,o,ho,ho,h.times_zero ci.1 ho,p.plus_zero (zero_axis ho) ho⟩
    rfl (h.mark_nonzero h.positive_unit) (p.one_times (zero_axis ho))

theorem one (check : PointCode.One Q e f W) : CodeView Q e f i W e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  exact test h check ⟨e,o,o,rfl,ho,h.times_zero ci.1 ho,p.plus_zero (.inl rfl) ho⟩
    rfl (h.mark_nonzero h.positive_unit) (p.one_times (.inl rfl))

theorem imag (check : PointCode.Imag Q e f W) : CodeView Q e f i W i := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  exact test h check ⟨o,e,i,ho,rfl,p.times_one r ci.1,p.commute ho (p.plus_zero ci.1 ho)⟩
    rfl (h.mark_nonzero h.positive_unit) (p.one_times ci.1)

theorem neg (g : CodeView Q e f i U x) (check : PointCode.Neg Q e f U W)
    (opp : Opposite Q e f x z) : CodeView Q e f i W z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨d,_,hd,num,dx⟩ := unpack g
  obtain ⟨o,ho,sm⟩ := opp
  have rd := numeral_radial hd
  obtain ⟨_,dz⟩ := p.product_exists r t rd ((p.vertical ho).mpr sm).axes.2.1
  have op := p.left_dist r t h.no_box sm dx dz (h.times_zero rd ho)
  exact test h check (num.neg h ⟨o,ho,op⟩) (denominator (c:=U) hd) (h.mark_nonzero ⟨_,hd⟩) dz

theorem add (g : CodeView Q e f i U x) (k : CodeView Q e f i V y)
    (check : PointCode.Add Q e f U V W) (s : Plus Q e f x y z) : CodeView Q e f i W z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,_,ha,m,ax⟩ := unpack g
  obtain ⟨b,_,hb,n,by'⟩ := unpack k
  have denA := denominator (c:=U) ha
  have denB := denominator (c:=V) hb
  obtain ⟨_,ab⟩ := p.product_exists r t (numeral_radial ha) (numeral_radial hb)
  obtain ⟨_,bu⟩ := p.product_exists r t (numeral_radial hb) m.axis
  obtain ⟨_,av⟩ := p.product_exists r t (numeral_radial ha) n.axis
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis bu) (product_axis av)
  have left := m.scale h denB (h.drawing_comm bu)
  have right := n.scale h denA (h.drawing_comm av)
  have nz := (p.product_nonzero r t ab).mpr ⟨h.mark_nonzero ⟨_,ha⟩,h.mark_nonzero ⟨_,hb⟩⟩
  exact test h check (left.add h right sum) ⟨a,denA,b,denB,ab⟩ nz
    (h.clear_sum ax by' s ab bu av sum)

theorem mul (g : CodeView Q e f i U x) (k : CodeView Q e f i V y)
    (check : PointCode.Mul Q e f U V W) (s : Times Q e f x y z) : CodeView Q e f i W z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨a,_,ha,m,ax⟩ := unpack g
  obtain ⟨b,_,hb,n,by'⟩ := unpack k
  obtain ⟨_,ab⟩ := p.product_exists r t (numeral_radial ha) (numeral_radial hb)
  obtain ⟨_,uv⟩ := p.product_exists r t m.axis n.axis
  have nz := (p.product_nonzero r t ab).mpr ⟨h.mark_nonzero ⟨_,ha⟩,h.mark_nonzero ⟨_,hb⟩⟩
  exact test h check (m.mul h n uv) ⟨a,denominator ha,b,denominator hb,ab⟩ nz
    (h.clear_product ax by' s ab uv)

theorem inv (g : CodeView Q e f i U x) (check : PointCode.Inv Q e f U W)
    (prod : Inverse Q e f x z) : CodeView Q e f i W z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨y,k⟩ := draw h W
  obtain ⟨_,_,_,_,dy⟩ := unpack k
  obtain ⟨_,xy⟩ := p.product_exists r t (second_axis (h.drawing_comm prod)) (second_axis dy)
  have unit : CodeView Q e f i ⟨1,0,0⟩ e := ⟨e,o,e,o,e,h.unit_number,ho,h.unit_number,
    h.times_zero ci.1 ho,p.plus_zero (.inl rfl) ho,p.one_times (.inl rfl)⟩
  have eq := view_single h (mul h g k check.2 xy) unit
  have nz := ((p.product_nonzero r t prod).mp (h.mark_nonzero h.positive_unit)).1
  exact cancel_factor (p.full_rays r t) nz (eq ▸ xy) prod ▸ k

#print axioms test
#print axioms add
#print axioms mul
#print axioms inv
end Sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
