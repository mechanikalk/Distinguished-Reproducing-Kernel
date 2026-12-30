import ThermalShell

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

/-- Compare bases by raising their ratio, using the count recovered on
    the axis. No choice of roots is needed. -/
theorem thermal_power_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (xy : ro_less Q e o x y)
    (xb : rpow_at Q e o x b u) (yb : rpow_at Q e o y b v)
    (nb : ¬ SameRow Q b o) : ro_less Q e o u v := by
  have rx := am_star_axis w (ro_self w px.1)
  obtain ⟨i,ri,_,_,xi,_⟩ := am_inverse w rx px.2
  obtain ⟨r,ir,_⟩ := am_total w ri y
  obtain ⟨_,xr,_⟩ := am_total w rx r
  have prod := am_move w xr am_refl am_refl (am_rev (am_assoc w xi ir am_one_left xr))
  have high := (ro_dilate w px (am_one_right w rx) prod).mpr xy
  have rr : Aligned Q e r := by
    obtain ⟨k,pk,ek⟩ := high
    exact am_star_axis w (ro_self w (ro_add w (ro_unit w).1 pk.1 ek))
  obtain ⟨p,_,rb,_⟩ := rpow_total w rr (rpow_count xb)
  exact (ro_dilate w (rpow_positive w px xb) (am_one_right w (rpow_axis w xb))
    ((rpow_product w prod xb rb).mp yb)).mp (rpow_above w high rb nb)

/-- For b<a, once D exceeds the gain to the power b, every positive
    shell below D satisfies (gain · J)^b < D^a. -/
theorem thermal_power_cool (w : rw_marked Q e o f M D P)
    (ba : ro_less Q e o b a) (nb : ¬ SameRow Q b o)
    (pm : ro_positive Q e o m) (mb : rpow_at Q e o m b p)
    (pj : ro_positive Q e o j) (jd : ro_less Q e o j d)
    (ed : ro_less Q e o e d) (pd : ro_less Q e o p d)
    (mj : am_mul Q e o m j z) (zb : rpow_at Q e o z b v)
    (da : rpow_at Q e o d a u) : ro_less Q e o v u := by
  obtain ⟨k,ck,nk,bk⟩ := (roc_gap w (rpow_count mb) (rpow_count da)).mp ba
  obtain ⟨l,cl,le⟩ := (rc_cases ck).resolve_left nk
  obtain ⟨g,pg,eg⟩ := ed
  have pos := ro_rise w pg.1 (ro_unit w) (an_swap w eg)
  have rd := am_star_axis w (ro_self w pos.1)
  obtain ⟨t,_,dk,_⟩ := rpow_total w rd ck
  have pt : ro_less Q e o p t := by
    rcases ro_cases w l with zero|live
    · have ek := (rc_add_zero w zero).mp (an_swap w le)
      exact ro_lt_rows w pd am_refl (rpow_congr w (rpow_one w rd) dk am_refl ek)
    exact ro_trans w pd (rpow_increasing w ⟨g,pg,eg⟩ (rpow_one w rd) dk
      ⟨l,⟨roc_nonnegative w cl,live⟩,an_swap w le⟩)
  obtain ⟨i,ri,db,_⟩ := rpow_total w rd (rpow_count mb)
  obtain ⟨y,md,_⟩ := am_total w (ad_axis w mj) d
  obtain ⟨s,ip,_⟩ := am_total w ri p
  have yb := (rpow_product w md mb db).mpr (aq_comm w ip (rpow_axis w mb))
  have zy := (ro_dilate w pm mj md).mp jd
  have vs := thermal_power_lt w (ro_times w pm pj mj) zy zb yb nb
  exact ro_trans w vs ((ro_dilate w (rpow_positive w pos db) ip
    ((rpow_add_iff w db dk bk).mp da)).mp pt)

/-- The gain two detects failure everywhere J≥D/2 and D>1. -/
theorem thermal_power_hot (w : rw_marked Q e o f M D P)
    (no : ¬ ro_less Q e o b a) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e m) (ed : ro_less Q e o e d)
    (cj : IntrinsicSum Q c j d) (ci : IntrinsicSum Q c i j)
    (ni : ro_real_square Q e o i)
    (mj : am_mul Q e o m j z) (zb : rpow_at Q e o z b v)
    (da : rpow_at Q e o d a u) : ¬ ro_less Q e o v u := by
  have jj := ad_right w (an_group w) two am_one_left am_one_left mj
  have di := an_swap w (az_rotate w (an_swap w ci) cj jj)
  obtain ⟨g,pg,eg⟩ := ed
  have pd := ro_rise w pg.1 (ro_unit w) (an_swap w eg)
  obtain ⟨p,_,db,_⟩ := rpow_total w (am_star_axis w (ro_self w pd.1)) (rpow_count zb)
  intro vu
  have pu : ro_less Q e o p u := by
    rcases ro_cases w i with iz|nz
    · have pv := rpow_congr w db zb ((rc_add_zero w iz).mp di) am_refl
      exact ro_lt_rows w vu (am_rev pv) am_refl
    exact ro_trans w (thermal_power_lt w pd ⟨i,⟨ni,nz⟩,di⟩ db zb nb) vu
  rcases ro_total w (rc_self w (rpow_count zb)) (rc_self w (rpow_count da)) with eq|ba|ab
  · exact ro_strict w pu (rpow_congr w db da am_refl eq)
  · exact no ba
  exact ro_reverse w pu (rpow_increasing w ⟨g,pg,eg⟩ da db ab)

#print axioms thermal_power_lt
#print axioms thermal_power_cool
#print axioms thermal_power_hot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
