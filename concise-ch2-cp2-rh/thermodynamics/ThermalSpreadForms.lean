import ThermalPairChannels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Let l be the sum of the second forms and U the product of
    the first spreads. Multiplying 3 + 4U = 9/G by G and using
    3l = 4G gives Ul + G = 3. -/
theorem thermal_spread_forms (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (nine : am_mul Q e o s s d)
    (sl : am_mul Q e o s l k) (cg : am_mul Q e o c G k)
    (gv : am_mul Q e o G V e) (cu : am_mul Q e o c U h)
    (sh : IntrinsicSum Q s h t) (dv : am_mul Q e o d V t)
    (ul : am_mul Q e o U l z) : IntrinsicSum Q z G s := by
  have rg := ad_axis w gv
  obtain ⟨_,gh,_⟩ := am_total w rg h
  have tg := am_compose w dv (am_reverse w gv) (am_one_right w (ad_axis w dv))
  obtain ⟨_,sg,_⟩ := am_total w (ad_axis w sl) G
  have uk := raq_cross w (aq_comm w cg rg) (aq_comm w cu (ad_axis w ul)) gh
  have sz := raq_cross w ul sl uk
  have add := ag_distrib w sh (aq_comm w sg rg) gh (aq_comm w tg rg)
  obtain ⟨y,zg⟩ := (an_group w).reversible.toProbeSum.total z G
  obtain ⟨_,sy,_⟩ := am_total w (ad_axis w sl) y
  have eq := (an_group w).single (ag_distrib w zg sz sg sy) (an_swap w add)
  exact (ag_rows w am_refl am_refl ((am_cancel w ps.2 sy nine).mpr eq)).mp zg

/-- Multiplying the raw energy by its first spread gives
    twice that reading as the common product of the spreads
    times the sum of this side's two form diagonals. -/
theorem thermal_spread_factor (w : rw_marked Q e o f M D P)
    (rt : am_mul Q e o r T v) (ta : am_mul Q e o T A H)
    (uh : am_mul Q e o u H i) (uv : am_mul Q e o u v U)
    (ri : am_mul Q e o r i g) : am_mul Q e o U A g := by
  obtain ⟨_,rh,_⟩ := am_total w (ad_axis w rt) H
  exact am_compose w uv (am_compose w rt ta rh) (raq_cross w rh uh ri)

/-- Combine the two spread readings. The first form sum
    contributes exactly one. The second contributes z. -/
theorem thermal_spread_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (xy : IntrinsicSum Q x y F) (wz : IntrinsicSum Q W t l)
    (xw : IntrinsicSum Q x W A) (yt : IntrinsicSum Q y t B)
    (fu : am_mul Q e o F U e) (ul : am_mul Q e o U l z) (zg : IntrinsicSum Q z G s)
    (rt : am_mul Q e o r T v) (rs : am_mul Q e o r S u)
    (ta : am_mul Q e o T A H) (sb : am_mul Q e o S B C)
    (uh : am_mul Q e o u H i) (vc : am_mul Q e o v C j)
    (uv : am_mul Q e o u v U) (ij : IntrinsicSum Q i j E) :
    ∃ h, IntrinsicSum Q E E h ∧ IntrinsicSum Q h G c := by
  have rr := ad_axis w rt
  obtain ⟨_,ri,_⟩ := am_total w rr i
  obtain ⟨_,rj,_⟩ := am_total w rr j
  obtain ⟨h,re,_⟩ := am_total w rr E
  have ua := thermal_spread_factor w rt ta uh uv ri
  have ub := thermal_spread_factor w rs sb vc (aq_comm w uv (ad_axis w vc)) rj
  obtain ⟨k,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  obtain ⟨_,uk,_⟩ := am_total w (ad_axis w ul) k
  have gh := (an_group w).single (ag_distrib w ab ua ub uk) (ag_distrib w ij ri rj re)
  have fl := raq_medial w xw yt xy wz ab
  have ez := ag_distrib w fl (am_reverse w fu) ul (am_move w uk am_refl am_refl gh)
  have sc := thermal_regroup w three two ((ri_double w two).mp four)
  exact ⟨h,(ri_double w two).mp re,thermal_regroup w ez zg (an_swap w sc)⟩

#print axioms thermal_spread_forms
#print axioms thermal_spread_factor
#print axioms thermal_spread_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
