import NativeGenerationPolar
import NativeGenerationCubic

/-! A dilation rescales the second difference along both inputs.
Compare this with linearity in the centre, using polarization twice. -/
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

variable {F G D : X → X → Prop} {h n : X}
open Projective (plus times)
variable (p : ReciprocalPanel Q e f i) (cF : Curve Q e F)
include p cF

theorem bend_scale (fa : F a b) (ax : Times Q e f a x u) (ay : Times Q e f a y v)
    (start : Bend Q e F x y n) (stop : Bend Q e F u v t) : Times Q e f b n t := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  have rn := (bend_axes start).2.2
  obtain ⟨_,_,_,_,_,_,_,xy,yx,fu,fv,fx,sum,dbl,step⟩ := start
  have ra := (cF.axis fa).1
  have rb := (cF.axis fa).2
  obtain ⟨_,au⟩ := m.product_exists r s ra (cF.axis fu).1
  obtain ⟨_,av⟩ := m.product_exists r s ra (cF.axis fv).1
  obtain ⟨_,gu⟩ := cF.total _ (product_axis au)
  obtain ⟨_,gv⟩ := cF.total _ (product_axis av)
  obtain ⟨_,gx⟩ := cF.total _ (product_axis ax)
  obtain ⟨_,bw⟩ := m.product_exists r s rb sum.2.2.1
  obtain ⟨_,bd⟩ := m.product_exists r s rb dbl.2.2.1
  obtain ⟨_,bn⟩ := m.product_exists r s rb rn
  have h := m.left_dist r s hb ((p.plus_iff _ _ _).mp xy) ax ay au
  have k := m.left_dist r s hb ((p.plus_iff _ _ _).mp yx) av ay ax
  have ux := response p cF fa fx ax gx
  have out := m.left_dist r s hb ((p.plus_iff _ _ _).mp sum)
    (response p cF fa fu au gu) (response p cF fa fv av gv) bw
  have dd := m.left_dist r s hb ((p.plus_iff _ _ _).mp dbl) ux ux bd
  have dt := m.left_dist r s hb ((p.plus_iff _ _ _).mp step) bd bn bw
  obtain ⟨_,ho⟩ := r.origin
  exact m.cancel ho dt (bend_read p cF h k gu gv gx out dd stop) ▸ bn

theorem double_curved (two : Plus Q e f e e t) (nt : ¬ Origin Q t)
    (k : Bend Q e F e t n) : ¬ Origin Q n := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,h,nz⟩ := cF.curved
  obtain ⟨_,ft⟩ := cF.total _ two.1
  obtain ⟨_,tt⟩ := bend_total p cF two.1 two.1
  have mul := m.times_one r two.1
  have prod := bend_scale p cF ft mul mul h tt
  have ne := (m.product_nonzero r s prod).mpr ⟨label_nonzero p cF ft nt,nz⟩
  exact ((m.product_nonzero r s (bend_linear p cF k tt)).mp ne).2

/-- B(1,2x) = x B(x,2). -/
theorem double_step (two : Plus Q e f e e t) (xx : Plus Q e f x x a)
    (k : Bend Q e F x t u) (l : Bend Q e F e a v) : Times Q e f x u v := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have rx := (bend_axes k).1
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,xe⟩ := m.sum_exists ho rx re
  obtain ⟨z,ez⟩ := m.solve ho re rx
  have rz := ((p.plus_iff _ _ _).mpr ez).2.1
  obtain ⟨_,neg⟩ := m.solve ho rz (zero_axis ho)
  have across := m.commute ho (Gap.ungroup p ez neg (m.plus_zero re ho))
  obtain ⟨_,u1⟩ := bend_total p cF re rz
  obtain ⟨_,v1⟩ := bend_total p cF re xe.1
  obtain ⟨_,ux⟩ := bend_total p cF rx rz
  obtain ⟨_,vx⟩ := bend_total p cF rx xe.1
  have base := polar p cF two (m.commute ho xe) across (bend_even p ⟨o,ho,neg⟩ u1) k v1
  have next := polar p cF xx xe (m.commute ho ez) ux l vx
  obtain ⟨_,xu⟩ := m.product_exists r s rx (bend_axes k).2.2
  have scale := m.left_dist r s hb base (bend_linear p cF u1 ux) xu (bend_linear p cF v1 vx)
  exact m.cancel ho scale next ▸ xu

theorem curve_cube (ne : ¬ Q e e) (fx : F x y) : Cube Q e x y := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have rx := (cF.axis fx).1
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,two⟩ := m.sum_exists ho re re
  obtain ⟨a,xx⟩ := m.sum_exists ho rx rx
  obtain ⟨n,atOne⟩ := bend_total p cF re two.1
  obtain ⟨u,atX⟩ := bend_total p cF rx two.1
  obtain ⟨v,other⟩ := bend_total p cF re xx.1
  obtain ⟨w,diag⟩ := bend_total p cF rx xx.1
  have nt : ¬ Origin Q t :=
    fun h => ne ((p.toPanel.edge (m.unit_pairing r)).mpr ⟨t,h,two⟩)
  have nn := double_curved p cF two nt atOne
  have xn := bend_linear p cF atOne atX
  have xu := double_step p cF two xx atX other
  have xv := bend_linear p cF other diag
  obtain ⟨_,xt⟩ := m.product_exists r s rx two.1
  have xe := m.times_one r rx
  have eq := m.single ho (m.left_dist r s hb two xe xe xt) xx
  have yn := bend_scale p cF fx xe (eq ▸ xt : Times Q e f x t a) atOne diag
  obtain ⟨b,bx⟩ := m.product_exists r s rx rx
  obtain ⟨c,cx⟩ := m.product_exists r s (product_axis bx) rx
  obtain ⟨_,bn⟩ := m.product_exists r s (product_axis bx) (bend_axes atOne).2.2
  have bv : Times Q e f b n v := m.mul_assoc r s hb bx xn bn xu ▸ bn
  obtain ⟨_,cn⟩ := m.product_exists r s (product_axis cx) (bend_axes atOne).2.2
  have cw : Times Q e f c n w := m.mul_assoc r s hb (p.drawing_comm cx) bv cn xv ▸ cn
  exact ⟨b,(p.times_iff _ _ _).mpr bx,(p.times_iff _ _ _).mpr
    (m.right_cancel r s hb nn cw yn ▸ cx)⟩

theorem curve_labels (ne : ¬ Q e e) (x z : X) : F x z ↔ Cube Q e x z := by
  refine ⟨curve_cube p cF ne,fun k => ?_⟩
  have rx := (cube_axes k).1
  obtain ⟨_,g⟩ := cF.total x rx
  obtain ⟨_,_,_,one⟩ := p.cube_value rx
  exact ((one _ (curve_cube p cF ne g)).trans (one z k).symm) ▸ g

omit p cF in
theorem curve_iff (m : Mobile Q e f i) : Curve Q e F ↔ ∀ x z, F x z ↔ Cube Q e x z :=
  ⟨fun h => curve_labels m.panel h (m.bootstrap.clean e),curve_of_cube m⟩

#print axioms bend_scale
#print axioms double_curved
#print axioms double_step
#print axioms curve_cube
#print axioms curve_labels
#print axioms curve_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
