import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c h i j k p r t u x y z A B C E F H R T U Y : X}

/-- Both orders of exponentiation have index T(kz). -/
theorem abc_bucket_iterate (w : rw_marked Q e o f M D P)
    (hT : rc_count Q e o T) (hz : rc_count Q e o z)
    (Tk : am_mul Q e o T k F) (Tz : am_mul Q e o T z i)
    (bF : rpow_at Q e o B F R) (rz : rpow_at Q e o R z A)
    (bi : rpow_at Q e o B i C) (ck : rpow_at Q e o C k E) : SameRow Q A E := by
  obtain ⟨q,hq,kz⟩ := cd_mul w (rpow_count ck) hz
  obtain ⟨v,_,Tq⟩ := cd_mul w hT hq
  have Fz := am_compose w Tk kz Tq
  have ik := am_compose w Tz (aq_comm w kz (cd_axis w hz)) Tq
  exact rpow_unique w (abc_power_iterate w bF rz Fz) (abc_power_iterate w bi ck ik)

/-- Split the height ceiling at t = z+p. Its kth power factors as
    R^z times (B^(Tp))^k. Since the label is at least R^z, the strict
    mass comparison excludes every radical above B^(Tp). -/
theorem abc_bucket_radical (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hc : rc_count Q e o c) (hj : rc_count Q e o j)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hT : rc_count Q e o T) (hz : rc_count Q e o z) (hp : rc_count Q e o p)
    (Tk : am_mul Q e o T k F) (Tt : am_mul Q e o T t h)
    (Tp : am_mul Q e o T p u) (zp : IntrinsicSum Q z p t)
    (bF : rpow_at Q e o B F R) (rz : rpow_at Q e o R z A)
    (bh : rpow_at Q e o B h H) (bu : rpow_at Q e o B u U)
    (aj : Within Q e o A j) (rk : rpow_at Q e o r k y)
    (ck : rpow_at Q e o c k x) (jy : am_mul Q e o j y Y)
    (yx : Smaller Q e o Y x) (cH : Within Q e o c H) : Within Q e o r U := by
  have nB := abc_digits_base_live w eB
  obtain ⟨i,hi,Tz⟩ := cd_mul w hT hz
  obtain ⟨C,bi,hC,nC,_⟩ := abc_power w hB nB hi
  obtain ⟨E,ce,_⟩ := abc_power w hC nC hk
  have ae := abc_bucket_iterate w hT hz Tk Tz bF rz bi ce
  have ca := rpow_move w ce am_refl am_refl (am_rev ae)
  have CU := (rpow_add_iff w bi bu (ag_distrib w zp Tz Tp Tt)).mp bh
  obtain ⟨_,_,_,live,unique⟩ := abc_power w hB nB (count_mul w hT hp Tp)
  have nU : ¬ SameRow Q U o := fun uo => live (am_trans (unique U bu) uo)
  have hU := abc_power_count w hB bu
  have hA := abc_power_count w hC ca
  have hy := abc_power_count w hr rk
  refine (abc_order w hr hU).resolve_right ?_
  intro Ur
  obtain ⟨V,uk,hV,_⟩ := abc_power w hU nU hk
  obtain ⟨g,hg,_,Vg⟩ := abc_power_strict w hU nU hr nr Ur nk uk rk
  obtain ⟨L,_,AV⟩ := cd_mul w hA hV
  have Hk := (rpow_product w CU ca uk).mpr AV
  have xL := abc_power_mono w hc (abc_power_count w hB bh) cH ck Hk
  have LY := abc_mul_mono w hV hj ⟨g,hg,Vg⟩ aj
    (aq_comm w AV (cd_axis w hV)) (aq_comm w jy (cd_axis w hy))
  exact read_no_back w yx (within_trans w xL LY)

#print axioms abc_bucket_iterate
#print axioms abc_bucket_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
