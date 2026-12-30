import AbcLiftUniform
import AbcLiftCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {F H L Y : X}

/-- A numerical restriction on every estimate at the next exponent.
    It holds for all front labels, including pairs with no representation
    by simultaneous powers. H may vary with the pair. -/
def AbcLiftLimit (Q : X → X → Prop) (e o F Y k z s : X) : Prop :=
  ∀ l H, IntrinsicSum Q k e l → rc_count Q e o H → (¬ SameRow Q H o) →
    AbcEstimate Q e o z s l H →
    ∃ r t W U V, AbcRadical Q e o Y r ∧ CountLength Q e o r t ∧
      rpow_at Q e o F t W ∧ am_mul Q e o W H U ∧ rpow_at Q e o U l V ∧ Smaller Q e o Y V

theorem abc_lift_stop (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hit : AbcParcelFront Q e o F Y x y k) (out : AbcPoint Q e o x y z m s) :
    AbcLiftLimit Q e o F Y k z s := by
  intro l H kl hH nH bound
  obtain ⟨hk,_,r,t,W,J,v,j,i,rad,len,Ft,div,Jj,_,entry⟩ := hit
  obtain ⟨sx,sy,_,hj,_,c,X',B,_,T,sum,sc,cX,YB,_,jB,TX,_⟩ := entry
  have cz := (an_group w).single sum out.2.2.2.2.2.1
  obtain ⟨_,_,pt,divisor⟩ := abc_smooth_point w hY sx sy out.2.2.2.2.1 sum sc
  have sY := cd_move w divisor (abc_point_unique w pt out am_refl am_refl).2.2 am_refl
  have hW := abc_power_count w hF Ft
  have nW := abc_power_live w hF nF Ft
  obtain ⟨_,_,⟨a,ha,_,va⟩,g,WJ,gv⟩ := div
  obtain ⟨p,_,Wj⟩ := cd_mul w hW hj
  have Yp := abc_slope_add w (abc_within_self w g) ⟨a,ha,va⟩ gv
    (ag_distrib w Jj WJ (am_one_right w (cd_axis w hW)) Wj)
  obtain ⟨hz,nz,_,_,hs,ns,_⟩ := abc_positive w out
  have hl := rc_succ hk kl
  obtain ⟨L,lL⟩ := (an_group w).reversible.toProbeSum.total l e
  have hL := rc_succ hl lL
  obtain ⟨A,zl,_⟩ := abc_power w hz nz hl
  obtain ⟨D',sL,hD,_⟩ := abc_power w hs ns hL
  obtain ⟨G,YL,hG,_⟩ := abc_power w hY nY hL
  obtain ⟨R,_,HD⟩ := cd_mul w hH hD
  obtain ⟨C,_,HG⟩ := cd_mul w hH hG
  have AC := within_trans w (bound A D' R ⟨zl,⟨L,lL,sL⟩,HD⟩)
    (abc_mul_mono w hH hG (abc_within_self w H) (abc_power_mono w hs hY
      (divisor_within w hs nY sY) sL YL) HD HG)
  obtain ⟨U,hU,WH⟩ := cd_mul w hW hH
  obtain ⟨V,Ul,_⟩ := abc_power w hU (aq_live w WH nW nH) hl
  exact ⟨r,t,W,U,V,rad,len,Ft,WH,Ul,abc_lift_cross w hY nY hz nz hW nW hH nH hj kl lL
    Wj Yp YB (rpow_move w cX cz am_refl am_refl) jB TX zl YL HG AC WH Ul⟩

/-- Every fixed coefficient fails at the very next exponent at
    sufficiently large front labels. -/
theorem abc_lift_index (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ Y x y z m s, rc_count Q e o Y → Smaller Q e o T Y →
        AbcParcelFront Q e o F Y x y k → AbcPoint Q e o x y z m s →
        ¬ AbcEstimate Q e o z s l H := by
  obtain ⟨T,hT,nT,price⟩ := abc_parcel_scaled w hH nH hF nF (rc_succ hk kl)
  refine ⟨T,hT,nT,?_⟩
  intro Y x y z m s hY TY hit out bound
  have keep := TY
  obtain ⟨u,hu,_,Tu⟩ := keep
  have nY := abc_add_live w hT hu nT Tu
  obtain ⟨r,t,W,U,V,rad,len,Ft,WH,Ul,YV⟩ := abc_lift_stop w hF nF hY nY hit out l H kl hH nH bound
  obtain ⟨v,hv,_,Vv⟩ := price Y r t W U V hY nY TY rad len Ft WH Ul
  exact read_no_back w YV ⟨v,hv,Vv⟩

#print axioms AbcLiftLimit
#print axioms abc_lift_stop
#print axioms abc_lift_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
