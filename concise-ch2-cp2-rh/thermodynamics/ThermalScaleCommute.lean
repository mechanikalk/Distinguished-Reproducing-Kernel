import ThermalLossProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Compare both orders of composing two measured shells.
    Each order transports the lower reading by the side coefficient
    and transfers part of it into the upper reading. The readings
    may be arbitrary rows before the comparison. -/
def ScaleCommute (Q : X → X → Prop) (e o d c j A F E C J G N : X) : Prop :=
  ∃ u v p q r s t z l h,
    am_mul Q e o c N p ∧ am_mul Q e o C F q ∧
    IntrinsicSum Q F p v ∧ IntrinsicSum Q N q v ∧
    am_mul Q e o d G r ∧ am_mul Q e o j N s ∧ IntrinsicSum Q r s t ∧
    am_mul Q e o E A z ∧ am_mul Q e o J F l ∧ IntrinsicSum Q z l h ∧
    IntrinsicSum Q A t u ∧ IntrinsicSum Q G h u

/-- The same pair of trial totals produces commuting increments.
    Reversing the shells preserves both product coefficients. -/
theorem thermal_scale_commute (w : rw_marked Q e o f M D P)
    (cj : IntrinsicSum Q c j d) (CJ : IntrinsicSum Q C J E)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N) :
    ScaleCommute Q e o d c j A F E C J G N := by
  have left : Aligned Q e d ∧ Aligned Q e c := by
    obtain ⟨_,_,_,dy,cb,_⟩ := first
    exact ⟨ad_axis w dy,ad_axis w cb⟩
  have right : Aligned Q e E ∧ Aligned Q e C := by
    obtain ⟨_,_,_,ey,cb,_⟩ := last
    exact ⟨ad_axis w ey,ad_axis w cb⟩
  obtain ⟨_,de,_⟩ := am_total w left.1 E
  obtain ⟨_,cc,_⟩ := am_total w left.2 C
  obtain ⟨u,v,r,s,p,t,dg,jn,cn,rs,at',fp,fwd⟩ := thermal_loss_product w cj de cc first last
  obtain ⟨u',v',z,l,q,h,ea,jf,cf,zl,gh,nq,rev⟩ := thermal_loss_product w CJ
    (aq_comm w de right.1) (aq_comm w cc right.2) last first
  obtain ⟨_,_,_,unique⟩ := thermal_step_loss w (am_closed w de right.1) (am_closed w cc right.2) Y B
  obtain ⟨uu,vv⟩ := unique u v fwd
  obtain ⟨uu',vv'⟩ := unique u' v' rev
  exact ⟨u,v,p,q,r,s,t,z,l,h,cn,cf,fp,
    (ag_rows w am_refl am_refl (am_trans vv' (am_rev vv))).mp nq,
    dg,jn,rs,ea,jf,zl,at',(ag_rows w am_refl am_refl (am_trans uu' (am_rev uu))).mp gh⟩

/-- In a comparison A + dx = x + B, the difference d − 1
    multiplies the unknown. No order or sign is needed. -/
theorem thermal_scale_commute_cancel (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d e) (aa : SameRow Q A a) (bb : SameRow Q B b)
    (dx : am_mul Q e o d x p) (dy : am_mul Q e o d y q)
    (ap : IntrinsicSum Q A p u) (xb : IntrinsicSum Q x B u)
    (aq : IntrinsicSum Q a q v) (yb : IntrinsicSum Q y b v) :
    SameRow Q x y := by
  obtain ⟨h,eh⟩ := (an_group w).reversible.onto e d
  have nh : ¬ SameRow Q h o := fun ho => nd (am_rev ((rc_add_zero w ho).mp eh))
  have rh := az_diff_axis w (am_star_axis w (ro_self w (ro_unit w).1)) (ad_axis w dx) eh
  obtain ⟨_,hx,_⟩ := am_total w rh x
  obtain ⟨_,hy,_⟩ := am_total w rh y
  have ax := az_difference w (an_swap w ap) xb (ad_right w (an_group w) eh am_one_left hx dx)
  have ay := az_difference w (an_swap w aq) yb (ad_right w (an_group w) eh am_one_left hy dy)
  exact (am_cancel w nh hx hy).mpr
    ((an_group w).cancel ((ag_rows w aa am_refl bb).mp ax) ay am_refl)

/-- A single reference with both coefficients different from one
    fixes the lower reading first. Its transfer then fixes the upper
    reading. The reference itself is needed only up to row agreement. -/
theorem thermal_scale_commute_unique (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d e) (nc : ¬ SameRow Q c e)
    (aa : SameRow Q A a) (ff : SameRow Q F b)
    (first : ScaleCommute Q e o d c j A F E C J G N)
    (last : ScaleCommute Q e o d c j a b E C J x y) :
    SameRow Q G x ∧ SameRow Q N y := by
  obtain ⟨_,_,_,_,_,s,_,_,_,_,cn,cf,fp,nq,dg,jn,rs,ea,jf,zl,at',gh⟩ := first
  obtain ⟨_,_,_,_,_,s',_,_,_,_,cy,cb,bp,yq,dx,jy,rs',ea',jb,zl',at'',xh⟩ := last
  have ny := thermal_scale_commute_cancel w nc ff (am_congr w cf cb am_refl ff) cn cy fp nq bp yq
  obtain ⟨_,as'⟩ := (an_group w).reversible.toProbeSum.total A s
  obtain ⟨_,as''⟩ := (an_group w).reversible.toProbeSum.total a s'
  have eq := (an_group w).single
    ((ag_rows w aa (am_congr w jn jy am_refl ny) am_refl).mp as') as''
  have hh := (an_group w).single ((ag_rows w (am_congr w ea ea' am_refl aa)
    (am_congr w jf jb am_refl ff) am_refl).mp zl) zl'
  have left := an_swap w (az_rotate w rs (an_swap w as') (an_swap w at'))
  have right := an_swap w (az_rotate w rs' (an_swap w as'') (an_swap w at''))
  exact ⟨thermal_scale_commute_cancel w nd eq hh dg dx left gh right xh,ny⟩

/-- Run the comparison in reverse at the reference shell.
    Agreement of the increments fixes the original signed totals. -/
theorem thermal_scale_totals_unique (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d e) (nc : ¬ SameRow Q c e)
    (aa : SameRow Q A G) (ff : SameRow Q F N)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o d c y b G N) :
    SameRow Q Y y ∧ SameRow Q B b := by
  obtain ⟨_,_,_,dy,cb,sf,af,ri⟩ := first
  obtain ⟨_,_,_,dy',cb',sn,gn,rj⟩ := last
  have ij := (an_group w).single ((ag_rows w aa ff am_refl).mp af) gn
  have zero (x : X) : IntrinsicSum Q x o x := (rc_add_zero w am_refl).mpr am_refl
  exact ⟨thermal_scale_commute_cancel w nd ij am_refl dy dy' (an_swap w ri) (zero Y)
    (an_swap w rj) (zero y),thermal_scale_commute_cancel w nc ff am_refl cb cb'
    (an_swap w sf) (zero B) (an_swap w sn) (zero b)⟩

#print axioms ScaleCommute
#print axioms thermal_scale_commute
#print axioms thermal_scale_commute_cancel
#print axioms thermal_scale_commute_unique
#print axioms thermal_scale_totals_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
