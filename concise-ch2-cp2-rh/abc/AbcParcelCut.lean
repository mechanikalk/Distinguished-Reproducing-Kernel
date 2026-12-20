import AbcParcelPrice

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

variable {H J : X}

/-- If (2H)^(m+1) < s, the quotient J from division by H is
    positive and 2HJ reaches s. Compare the two products at m+1. -/
theorem abc_parcel_cut (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (ml : IntrinsicSum Q m e l) (Hd : am_mul Q e o H d q) (ql : rpow_at Q e o q l y)
    (ys : Smaller Q e o y s) (sm : rpow_at Q e o s m x)
    (div : CountDivision Q e o H s J r) :
    (¬ SameRow Q J o) ∧ ∀ z, rpow_at Q e o J l z → Smaller Q e o x z := by
  have hd := rc_succ (count_one w) two
  have hq := count_mul w hH hd Hd
  have nq := aq_live w Hd nH (roc_live w (count_one w) two)
  have hy := abc_power_count w hq ql
  have hx := abc_power_count w hs sm
  have nx := abc_power_live w hs ns sm
  have qy := abc_radix_bound w (roc_live w (rpow_count sm) ml) hq nq ql
  have Hy := within_trans w (divisor_within w hH nq ⟨d,hd,Hd⟩) qy
  obtain ⟨hJ,hr,⟨a,ha,_,ra⟩,v,HJ,vr⟩ := div
  have nJ : ¬ SameRow Q J o := by
    intro Jo
    have rs := (rc_add_zero w ((am_zero w HJ).mpr (.inr Jo))).mp (an_swap w vr)
    exact read_no_back w ys (within_trans w ⟨a,ha,(ag_rows w rs am_refl am_refl).mp ra⟩ Hy)
  refine ⟨nJ,?_⟩
  intro z Jl
  have hz := abc_power_count w hJ Jl
  obtain ⟨u,hu,qJ⟩ := cd_mul w hq hJ
  obtain ⟨v',_,dv'⟩ := cd_mul w hd (count_mul w hH hJ HJ)
  have vu := am_congr w (am_compose w (aq_comm w Hd (cd_axis w hd)) HJ dv') qJ
    am_refl am_refl
  have dv := am_move w dv' am_refl am_refl vu
  have Hv := divisor_within w hH (aq_live w HJ nH nJ) ⟨J,hJ,HJ⟩
  have su := abc_slope_add w (abc_within_self w v) (within_trans w ⟨a,ha,ra⟩ Hv)
    vr ((ri_double w two).mp dv)
  obtain ⟨b,_,sx⟩ := cd_mul w hs hx
  obtain ⟨c,_,yz⟩ := cd_mul w hy hz
  obtain ⟨g,_,yx⟩ := cd_mul w hy hx
  have bc := abc_power_mono w hs hu su (rpow_succ sm ml sx) ((rpow_product w qJ ql Jl).mpr yz)
  have gb := (abc_dilate w hy hs hx nx (aq_comm w yx (cd_axis w hx))
    (aq_comm w sx (cd_axis w hx))).mp ys
  exact (abc_order w hz hx).resolve_left fun zx =>
    read_no_back w gb (within_trans w bc (abc_mul_mono w hy hx (abc_within_self w y) zx yz yx))

#print axioms abc_parcel_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
