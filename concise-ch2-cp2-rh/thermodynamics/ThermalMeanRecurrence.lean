import ThermalCountMean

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At count m the power increment is the old mean plus
    (m+1) times the change in the mean. -/
theorem thermal_mean_increment (w : rw_marked Q e o f M D P)
    (eh : IntrinsicSum Q e h x) (ms : IntrinsicSum Q m e s)
    (ma : CountMean Q e o x m a) (sb : CountMean Q e o x s b)
    (ad : IntrinsicSum Q a d b) (my : rpow_at Q e o x m y)
    (hy : am_mul Q e o h y c) (sd : am_mul Q e o s d p) :
    IntrinsicSum Q a p c := by
  obtain ⟨y',i,my',mi,ei⟩ := ma
  obtain ⟨z,j,sz,sj,ej⟩ := sb
  have g := an_group w
  have ey := (ag_rows w am_refl am_refl (rpow_congr w my' my am_refl am_refl)).mp ei
  have yc := ad_right w g eh am_one_left hy ((rpow_step w my ms).mp sz)
  have ic := an_swap w (az_difference w yc ej ey)
  obtain ⟨u,sa,_⟩ := am_total w (ad_axis w sd) a
  have ia := ad_right w g ms mi am_one_left sa
  have up := ag_distrib w ad sa sd sj
  exact an_swap w (az_difference w up ic ia)

/-- The first change satisfies 2D₁=(x-1)², including at x=1. -/
theorem thermal_mean_first (w : rw_marked Q e o f M D P)
    (eh : IntrinsicSum Q e h x) (hh : am_mul Q e o h h g)
    (md : MeanStep Q e o x e d) : IntrinsicSum Q d d g := by
  obtain ⟨s,a,b,es,ma,sb,ad⟩ := md
  have rh := ad_axis w hh
  have rx := an_sum_axis w am_unit rh eh
  have xm := rpow_one w rx
  have ah := thermal_mean_same w (ro_unit w) am_refl ma ⟨x,h,xm,am_one_left,eh⟩
  obtain ⟨c,hx,_⟩ := am_total w rh x
  obtain ⟨p,sd,_⟩ := am_total w (an_sum_axis w am_unit am_unit es) d
  have ap := thermal_mean_increment w eh es ma sb ad xm hx sd
  have hg := ag_distrib w eh (am_one_right w rh) hh hx
  have pg := (an_group w).cancel ((ag_rows w ah am_refl am_refl).mp ap) hg am_refl
  exact (ri_double w es).mp (am_move w sd am_refl am_refl pg)

/-- The two adjacent changes obey (m+2)D_{m+1}=mD_m+(x-1)²x^m.
    All terms are measured at a common positive count. -/
theorem thermal_mean_recurrence (w : rw_marked Q e o f M D P)
    (eh : IntrinsicSum Q e h x) (hh : am_mul Q e o h h g)
    (pm : ro_positive Q e o m) (ms : IntrinsicSum Q m e s)
    (md : MeanStep Q e o x m d) (sf : MeanStep Q e o x s a)
    (my : rpow_at Q e o x m y) (gy : am_mul Q e o g y z)
    (mp : am_mul Q e o m d p) (st : IntrinsicSum Q s e t)
    (tq : am_mul Q e o t a q) : IntrinsicSum Q p z q := by
  obtain ⟨r,b,c,mr,mb,rc,bc⟩ := md
  obtain ⟨v,i,j,sv,si,vj,ij⟩ := sf
  have laws := an_group w
  have rs := laws.single mr ms
  have vt := laws.single sv st
  have ps := ro_rise w pm.1 (ro_unit w) ms
  have ci := thermal_mean_same w (ro_pos_transfer w ps (am_rev rs)) rs rc si
  obtain ⟨l,hy,_⟩ := am_total w (ad_axis w hh) y
  obtain ⟨u,rd,_⟩ := am_total w (an_sum_axis w (ad_axis w mp) am_unit mr) d
  have bu := thermal_mean_increment w eh mr mb rc bc my hy rd
  have dp := an_swap w (ad_right w laws mr mp am_one_left rd)
  have cp := thermal_regroup w bc dp bu
  obtain ⟨Y,_,sy,_⟩ := rpow_total w my.1 (rc_succ (rpow_count my) ms)
  obtain ⟨Z,hY,_⟩ := am_total w (ad_axis w hh) Y
  have iq := thermal_mean_increment w eh sv si vj ij sy hY (am_move w tq (am_rev vt) am_refl am_refl)
  have xy := (rpow_step w my ms).mp sy
  have yl := ad_right w laws eh am_one_left hy xy
  obtain ⟨b',hl,_⟩ := am_total w (ad_axis w hh) l
  have bz := am_congr w (am_compose w hh hy hl) gy am_refl am_refl
  have lz := ag_distrib w yl hy (am_move w hl am_refl am_refl bz) hY
  exact an_swap w (az_difference w lz iq ((ag_rows w ci am_refl am_refl).mp cp))

#print axioms thermal_mean_increment
#print axioms thermal_mean_first
#print axioms thermal_mean_recurrence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
