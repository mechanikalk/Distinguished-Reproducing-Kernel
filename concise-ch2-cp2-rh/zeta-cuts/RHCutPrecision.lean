import RHCutRational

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

/-- A positive rational gap d clears to a positive whole number.
    Its own denominator therefore witnesses 1 ≤ a d. -/
theorem cut_denominator (w : rw_marked Q e o f M D P)
    (rd : ZRational Q e o d) (pd : ro_positive Q e o d) :
    ∃ a b y, rc_count Q e o a ∧ am_mul Q e o a d b ∧
      ro_real_square Q e o y ∧ IntrinsicSum Q e y b := by
  obtain ⟨a,b,ca,la,hb,ad⟩ := rd
  have pb := ro_times w ⟨roc_nonnegative w ca,la⟩ pd ad
  rcases hb with cb|⟨y,cy,yb⟩
  · obtain ⟨y,cy,ye⟩ := (rc_cases cb).resolve_left pb.2
    exact ⟨a,b,y,ca,ad,roc_nonnegative w cy,an_swap w ye⟩
  exact False.elim (pb.2 (ro_proper w (roc_nonnegative w cy) pb.1 yb).2)

/-- For n=a+1 the certified width 1/n is strictly smaller than d.
    This argument applies to any scalar gap with a count bound. -/
theorem cut_precision (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (pd : ro_positive Q e o d) (cover : ∃ a b y, rc_count Q e o a ∧ am_mul Q e o a d b ∧
      ro_real_square Q e o y ∧ IntrinsicSum Q e y b) :
    ∃ n s h r, CutInterval Q e o K k j n s h ∧
      IntrinsicSum Q s r h ∧ ro_positive Q e o r ∧ ro_less Q e o r d := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨a,b,y,ca,ad,py,ey⟩ := cover
  obtain ⟨n,an'⟩ := total a e
  have pn := ro_rise w (roc_nonnegative w ca) (ro_unit w) an'
  obtain ⟨s,h,one⟩ := cut_interval w kval ck cj (rc_succ ca an') pn.2
  obtain ⟨r,nr,sr⟩ := id one.2
  obtain ⟨_,nd,_⟩ := am_total w (ad_axis w nr) d
  obtain ⟨u,yd⟩ := total y d
  have eu := az_rotate w ey yd (ad_right w group an' ad am_one_left nd)
  exact ⟨n,s,h,r,one,sr,cut_inverse w pn nr,
    (ro_dilate w pn nr nd).mpr ⟨u,ro_rise w py pd yd,eu⟩⟩

/-- A single finite section resolves a rational comparison. -/
theorem cut_locate (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (lt : ro_less Q e o x y) :
    ∃ n s h, CutInterval Q e o K k j n s h ∧ (ro_less Q e o x s ∨ ro_less Q e o h y) := by
  obtain ⟨d,pd,xd⟩ := lt
  have bound := cut_denominator w (zr_sub w ry rx xd) pd
  obtain ⟨n,s,h,r,one,sr,_,rd⟩ := cut_precision w kval ck cj pd bound
  refine ⟨n,s,h,one,?_⟩
  rcases ro_total w (zr_real w rx) (ro_self w (cut_data w kval one).2.2.1) with same|xs|sx
  · exact .inr (cut_translate w rd ((ag_rows w (am_rev same) am_refl am_refl).mp sr) xd)
  · exact .inl xs
  obtain ⟨_,xr⟩ := (an_group w).reversible.toProbeSum.total x r
  exact .inr (ro_trans w (cut_translate w sx (an_swap w sr) (an_swap w xr))
    (cut_translate w rd xr xd))

#print axioms cut_denominator
#print axioms cut_precision
#print axioms cut_locate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
