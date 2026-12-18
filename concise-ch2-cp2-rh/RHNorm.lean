import RHLattice
import Reconstruction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The norm is a graph on the scalar axis. It uses the recovered adjoint. -/
def NormAt (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ y, am_star Q e o x y ∧ am_mul Q e o x y n

theorem norm_unique (w : rw_marked Q e o f M D P)
    (hx : NormAt Q e o x a) (hy : NormAt Q e o x b) : SameRow Q a b := by
  obtain ⟨_,xu,au⟩ := hx
  obtain ⟨_,xv,bv⟩ := hy
  exact am_congr w au bv am_refl (am_star_congr w xu xv am_refl)

theorem norm_zero (w : rw_marked Q e o f M D P) (hx : NormAt Q e o x a) :
    SameRow Q a o ↔ SameRow Q x o := by
  obtain ⟨y,xy,m⟩ := hx
  refine ⟨fun h => ((am_zero w m).mp h).elim id ?_,fun h => (am_zero w m).mpr (.inl h)⟩
  exact fun yo => am_star_congr w (am_star_rev w xy) am_star_zero yo

theorem norm_mul (w : rw_marked Q e o f M D P)
    (hx : NormAt Q e o x a) (hy : NormAt Q e o y b)
    (xy : am_mul Q e o x y z) (hz : NormAt Q e o z c) : am_mul Q e o a b c := by
  obtain ⟨u,xu,xm⟩ := hx
  obtain ⟨v,yv,ym⟩ := hy
  obtain ⟨t,zt,zm⟩ := hz
  obtain ⟨p,uv,_⟩ := am_total w (am_star_axis w (am_star_rev w xu)) v
  have pt := am_star_congr w (ac_star_product w xu yv xy uv) zt am_refl
  exact aq_quad w xy (am_move w uv am_refl am_refl pt) xm ym zm

theorem turn_star (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (ij : am_star Q e o i j) :
    IntrinsicSum Q i j o ∧ am_mul Q e o i j e := by
  obtain ⟨n,en,ii⟩ := hi
  have neg := an_skew w en ii ij
  exact ⟨neg,an_square_inverse w en ii neg⟩

/-- Compute the conjugate coordinate by coordinate, including its sign. -/
theorem gaussian_reflect (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (iy : am_mul Q e o i y u) (xu : IntrinsicSum Q x u z) :
    ∃ j v t, am_star Q e o i j ∧ am_mul Q e o j y v ∧
      IntrinsicSum Q u v o ∧ IntrinsicSum Q x v t ∧
      am_star Q e o z t ∧ Gaussian Q e o i t := by
  have g := an_group w
  have ri := ad_axis w iy
  obtain ⟨j,rj,ij,_,_⟩ := am_star_total w ri
  obtain ⟨v,jy,_⟩ := am_total w rj y
  have uv := ad_right w g (turn_star w hi ij).1 iy jy am_zero_left
  obtain ⟨t,xv⟩ := g.reversible.toProbeSum.total x v
  have zt := ap_star_add w (whole_real w hx)
    (ac_star_product w ij (whole_real w hy) iy jy) xu xv
  obtain ⟨d,yd,_⟩ := g.inverse y
  obtain ⟨p,ip,_⟩ := am_total w ri d
  have pv := an_unique w (ag_distrib w yd iy ip (am_zero_right w ri)) uv
  exact ⟨j,v,t,ij,jy,uv,xv,zt,x,d,v,hx,whole_neg w hy yd,am_move w ip am_refl am_refl pv,xv⟩

theorem gaussian_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (zt : am_star Q e o z t) : Gaussian Q e o i t := by
  obtain ⟨x,y,u,hx,hy,iy,xu⟩ := hz
  obtain ⟨_,_,_,_,_,_,_,zv,hv⟩ := gaussian_reflect w hi hx hy iy xu
  exact gaussian_move w hv (am_star_congr w zv zt am_refl)

/-- The trace is twice the real coefficient. -/
theorem gaussian_trace (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (iy : am_mul Q e o i y u) (xu : IntrinsicSum Q x u z)
    (zt : am_star Q e o z t) (sum : IntrinsicSum Q z t s) :
    IntrinsicSum Q x x s := by
  obtain ⟨_,v,r,_,_,uv,xv,zr,_⟩ := gaussian_reflect w hi hx hy iy xu
  obtain ⟨p,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  have tr := am_star_congr w zt zr am_refl
  have po := raq_medial w xu xv xx uv ((ag_rows w am_refl tr am_refl).mp sum)
  exact (ag_rows w am_refl am_refl ((rc_add_zero w am_refl).mp po)).mp xx

theorem gaussian_coordinates (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hx : Whole Q e o x) (hy : Whole Q e o y)
    (iy : am_mul Q e o i y u) (xu : IntrinsicSum Q x u z)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (ib : am_mul Q e o i b v) (av : IntrinsicSum Q a v z) : x = a ∧ y = b := by
  have ra := am_star_axis w (whole_real w ha)
  have rb := am_star_axis w (whole_real w hb)
  obtain ⟨t,_,zt,_,_⟩ := am_star_total w (an_sum_axis w ra (am_closed w ib rb) av)
  obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total z t
  have xx := gaussian_trace w hi hx hy iy xu zt sum
  have aa := gaussian_trace w hi ha hb ib av zt sum
  have xa := ri_half_unique w xx aa am_refl
  have uv := (an_group w).cancel ((ag_rows w xa am_refl am_refl).mp xu) av am_refl
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w (ad_axis w iy)
  have ni : ¬ SameRow Q i o := fun h =>
    am_one_live w ((norm_zero w ⟨j,ij,(turn_star w hi ij).2⟩).mpr h)
  exact ⟨pin (rw_exact pin ra) xa,pin (rw_exact pin rb) ((am_cancel w ni iy ib).mpr uv)⟩

/-- The norm of x+iy is x²+y² and is an internal count. -/
theorem norm_squares (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (iy : am_mul Q e o i y u) (xu : IntrinsicSum Q x u z)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (ab : IntrinsicSum Q a b c) : NormAt Q e o z c ∧ rc_count Q e o c := by
  obtain ⟨j,v,t,ij,jy,_,xv,_,_⟩ := gaussian_reflect w hi hx hy iy xu
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  have pair := ro_norm_sum w (whole_real w hx) (whole_real w hy) xx yy ab ij neg inv iy jy xu xv
  exact ⟨⟨t,pair⟩,count_add w (whole_square w hx xx) (whole_square w hy yy) ab⟩

theorem gaussian_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) : ∃ n, NormAt Q e o z n ∧ rc_count Q e o n := by
  obtain ⟨x,y,u,hx,hy,iy,xu⟩ := hz
  obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
  obtain ⟨b,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
  obtain ⟨n,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨n,norm_squares w hi hx hy iy xu xx yy ab⟩

#print axioms norm_unique
#print axioms norm_zero
#print axioms norm_mul
#print axioms turn_star
#print axioms gaussian_reflect
#print axioms gaussian_star
#print axioms gaussian_trace
#print axioms gaussian_coordinates
#print axioms norm_squares
#print axioms gaussian_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
