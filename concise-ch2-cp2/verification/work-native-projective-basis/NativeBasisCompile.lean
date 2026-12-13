import NativeBasisDigits
import NativeBasisMate
import NativeBasisSound
import NativeBasisExpr

/-! Compile each finite expression directly. The labels are determined by
integer terms alone. No representative is chosen during compilation. -/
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

open Sound (Pair)
open IntegerTerm (denominator)
variable {A B D : IntegerTerm} {C H : GaussianCode}

def label (A B D : IntegerTerm) : GaussianCode :=
  ⟨literalOf A,literalOf B,indexOf D⟩

def sumLabel (C H : GaussianCode) :=
  label (.add (.mul (.lit C.re) (denominator H)) (.mul (.lit H.re) (denominator C)))
    (.add (.mul (.lit C.im) (denominator H)) (.mul (.lit H.im) (denominator C)))
    (.mul (denominator C) (denominator H))

def normTerm (C : GaussianCode) : IntegerTerm :=
  .add (.mul (.lit C.re) (.lit C.re)) (.mul (.lit C.im) (.lit C.im))

def mateLabel (C : GaussianCode) :=
  label (.neg (.mul (.lit C.re) (denominator C)))
    (.neg (.mul (.lit C.im) (denominator C))) (normTerm C)

def compile : Expr → GaussianCode
  | .zero => ⟨0,0,0⟩
  | .unit => ⟨1,0,0⟩
  | .imag => ⟨0,1,0⟩
  | .shift a b => sumLabel (compile a) (mateLabel (compile b))

variable (h : Basic Q e f i)
include h

theorem read_pair (u : Pair Q e f i A B s) (num : Numeral Q e f (indexOf D).succ d)
    (m : Times Q e f d x s) : CodeView Q e f i (label A B D) x := by
  obtain ⟨_,_,_,a,b,c,g⟩ := u
  exact ⟨_,_,_,_,_,h.literal_of a,h.literal_of b,num,c,g,m⟩

theorem sum_label (u : CodeView Q e f i C x) (v : CodeView Q e f i H y)
    (sum : Plus Q e f x y z) : CodeView Q e f i (sumLabel C H) z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,_,ha,m,ax⟩ := Sound.unpack u
  obtain ⟨b,_,hb,n,by'⟩ := Sound.unpack v
  have da := CodeDraw.denominator (c:=C) ha
  have db := CodeDraw.denominator (c:=H) hb
  obtain ⟨c,ab⟩ := p.product_exists r pr (numeral_radial ha) (numeral_radial hb)
  obtain ⟨_,ut⟩ := p.product_exists r pr m.axis (numeral_radial hb)
  obtain ⟨_,vt⟩ := p.product_exists r pr n.axis (numeral_radial ha)
  obtain ⟨_,add⟩ := p.sum_exists ho (product_axis ut) (product_axis vt)
  have den : IntegerTerm.Draw Q e f (.mul (denominator C) (denominator H)) c :=
    ⟨_,da,_,db,ab⟩
  exact read_pair h ((m.scale h db ut).add h (n.scale h da vt) add)
    (h.index_of den (h.mark_product ⟨_,ha⟩ ⟨_,hb⟩ ab))
    (h.clear_sum ax by' sum ab (h.drawing_comm ut) (h.drawing_comm vt) add)

theorem mate_label (u : CodeView Q e f i C x) (mate : Mate Q e x y) :
    CodeView Q e f i (mateLabel C) y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨d,s,hd,g,dx⟩ := Sound.unpack u
  have md : PositiveMark Q e f d := ⟨_,hd⟩
  have dd := CodeDraw.denominator (c:=C) hd
  rcases mate.2.2 with ⟨ox,oy⟩|edge
  · obtain rfl := (p.full_rays r pr).single (h.times_zero md.axis ox) dx
    have zero := h.drawing_comm (h.times_zero md.axis ox)
    obtain ⟨b,hb⟩ := h.number (indexOf (normTerm C)).succ
    have neg : Opposite Q e f x x := ⟨_,ox,p.plus_zero (zero_axis ox) ox⟩
    have eq := p.zero_unique oy ox
    subst y
    exact read_pair h ((g.scale h dd zero).neg h neg) hb (h.times_zero (numeral_radial hb) ox)
  · obtain ⟨z,drawn,mark,norm⟩ := h.pair_norm g
    obtain ⟨_,sd⟩ := p.product_exists r pr g.axis md.axis
    obtain ⟨nz,w,neg,zy⟩ := h.polar_multiply md dx norm sd mate edge
    exact read_pair h ((g.scale h dd sd).neg h neg)
      (h.index_of drawn ((h.positive_mark_iff _).mp ⟨mark,nz⟩)) zy

theorem compile_value {t : Expr} (v : t.Value Q e i x) :
    CodeView Q e f i (compile t) x := by
  induction t generalizing x with
  | zero => exact sound h (Encoding.zero h v)
  | unit => exact (show x=e from v).symm ▸ sound h (Encoding.one h)
  | imag => exact (show x=i from v).symm ▸ sound h (Encoding.imag h)
  | shift a b ha hb =>
    obtain ⟨_,_,u,w,_,m,k⟩ := v
    exact sum_label h (ha u) (mate_label h (hb w) m) ((h.panel.plus_iff _ _ _).mp k)

theorem compile_iff (t : Expr) (x : X) :
    PointEncoded Q e f i (compile t) x ↔ t.Value Q e i x := by
  refine ⟨?_,fun v => complete h (compile_value h v)⟩
  intro enc
  obtain ⟨_,_,v,_⟩ := expr_value h t
  exact view_single h (compile_value h v) (sound h enc) ▸ v

theorem print_iff (C : GaussianCode) (x : X) :
    (Flow.toExpr C).Value Q e i x ↔ PointEncoded Q e f i C x :=
  (expr_of_view h C x).trans ⟨complete h,sound h⟩

#print axioms compile
#print axioms compile_iff
#print axioms print_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
