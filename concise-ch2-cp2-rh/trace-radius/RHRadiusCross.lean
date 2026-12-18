import RHRadiusPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- If R=Z+Z* is nonnegative, the cross term of W+ZU is W U R.
    The remaining summand is strictly positive since W is positive. -/
theorem radius_cross (w : rw_marked Q e o f M D P)
    (pw : ro_positive Q e o W) (pu : ro_real_square Q e o U)
    (zy : am_star Q e o Z Y) (zr : IntrinsicSum Q Z Y R)
    (zu : am_mul Q e o Z U p) (wp : IntrinsicSum Q W p b)
    (nb : NormAt Q e o b h) (wu : am_mul Q e o W U i) (ir : am_mul Q e o i R j) :
    ∃ q, ro_positive Q e o q ∧ IntrinsicSum Q q j h := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have sw := ro_self w pw.1
  have rw := ad_axis w wu
  have su := ro_self w pu
  have ru := am_star_axis w su
  obtain ⟨t,yu,_⟩ := am_total w (am_star_axis w (am_star_rev w zy)) U
  have pt := ac_star_product w zy su zu yu
  obtain ⟨y,uy,_⟩ := am_total w ru R
  have py := ag_distrib w zr (aq_comm w zu ru) (aq_comm w yu ru) uy
  obtain ⟨_,wy,_⟩ := am_total w rw y
  have wj := am_move w wy am_refl am_refl (am_rev (am_assoc w wu uy ir wy))
  obtain ⟨a,ww,_⟩ := am_total w rw W
  obtain ⟨l,pp,_⟩ := am_total w (am_star_axis w pt) t
  obtain ⟨q,al⟩ := total a l
  have pa : ro_positive Q e o a := ⟨⟨W,sw,ww⟩,aq_live w ww pw.2 pw.2⟩
  exact ⟨q,ro_rise w (rr_norm w pt pp) pa (an_swap w al),
    residual_translate w sw pt wp pp ww py wj al nb⟩

/-- Cancel the second-column norm. Its vanishing would contradict
    the strictly positive remainder in the preceding identity. -/
theorem radius_cancel (w : rw_marked Q e o f M D P)
    (pk : ro_positive Q e o k) (rv : Aligned Q e v)
    (zy : am_star Q e o Z Y) (zr : IntrinsicSum Q Z Y R) (pr : ro_real_square Q e o R)
    (tv : ap_value Q e o T v b) (vv : ap_value Q e o v v m) (zm : am_mul Q e o Z m p)
    (ep : IntrinsicSum Q k p a) (lf : IntrinsicSum Q a c b) (hf : WorkCone Q e o Z c)
    (nt : NormAt Q e o T h) (kr : am_mul Q e o k R E) :
    ∃ q, ro_real_square Q e o q ∧ IntrinsicSum Q E q h := by
  obtain ⟨W,U,_,_,A,I,H,L,pw,pu,_,_,_,_,zu,wy,wu,km,pL,ml⟩ :=
    gap_weights w pk vv zm ep lf hf
  obtain ⟨B,nb⟩ := scalar_norm w tv.1
  have tm := gap_product w rv nt vv tv nb
  obtain ⟨J,ir,_⟩ := am_total w (am_closed w wu (am_star_axis w (ro_self w pu))) R
  obtain ⟨q,pq,qj⟩ := radius_cross w pw pu zy zr zu wy nb wu ir
  have live : ¬ SameRow Q m o := by
    intro mo
    have pb := ro_rise w (ro_product w (ro_product w pw.1 pu wu) pr ir) pq (an_swap w qj)
    exact pb.2 ((am_zero w tm).mpr (.inr mo))
  exact gap_cancel w ⟨ro_diag w vv,live⟩ pr pL pq.1 km kr ml ir tm qj

#print axioms radius_cross
#print axioms radius_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
