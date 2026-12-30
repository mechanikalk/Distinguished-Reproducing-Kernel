import BNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q d x m p h k b A J R S H V U : X}

/-- The change from the anchor slope to the contact slope, multiplied
    by twice the anchor slope, recovers the signed distance difference. -/
theorem bw_intercept (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (xr : IntrinsicSum Q x d R) (rs : am_mul Q e o R S J)
    (nr : ¬ SameRow Q R o) (sum : IntrinsicSum Q R S H)
    (va : IntrinsicSum Q V A H) (mm : am_mul Q e o m m V)
    (mr : am_mul Q e o m R U) (hit : BPContact Q e o p x U)
    (mp : IntrinsicSum Q m h p) (mh : am_mul Q e o m h k)
    (kk : IntrinsicSum Q k k b) : IntrinsicSum Q S b R := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨a,_,z,t,xx,twice,triple,pU,tt⟩ := hit
  have ax := ad_axis w xx
  have ar := ad_axis w rs
  have ad := az_diff_axis w ax ar xr
  have aq := ad_axis w qd
  have aA := ad_axis w Ad
  -- Contact gives 2pU = 3x². Adding 2AR to both sides gives 3R² + J.
  obtain ⟨_,qa,_⟩ := am_total w aq a
  have qz := am_move w qa am_refl am_refl (grp.single
    (ad_right w grp (an_swap w en) ((ri_double w two).mpr twice) am_one_left qa) triple)
  obtain ⟨L,qx,_⟩ := am_total w aq x
  obtain ⟨_,Ax,_⟩ := am_total w aA x
  obtain ⟨C,AR,_⟩ := am_total w aA R
  obtain ⟨_,RL,_⟩ := am_total w ar L
  have step := ad_right w grp xr (aq_comm w (am_compose w qx xx qz) ax)
    (bhc_assoc w (aq_comm w qd ad) qx Ax) RL
  obtain ⟨K,qR,_⟩ := am_total w aq R
  obtain ⟨W,RR,_⟩ := am_total w ar R
  obtain ⟨_,RK,_⟩ := am_total w ar K
  have RA := aq_comm w AR ar
  have full := ag_distrib w (ag_distrib w xr qx qd qR) RL RA RK
  obtain ⟨_,WW⟩ := plus W W
  have qW := bhc_assoc w qR RR (aq_comm w RK (am_closed w qR ar))
  have three := ad_right w grp en am_one_left ((ri_double w two).mpr WW) qW
  obtain ⟨i,zC⟩ := plus z C
  obtain ⟨_,iC⟩ := plus i C
  have FJ := bp_swap w (defect_assoc w step (ag_distrib w xr Ax Ad AR) zC) iC full
  -- The other reading of pU + AR is RH + Rk.
  obtain ⟨_,ml,_⟩ := am_total w (ad_axis w mm) p
  have rt := aq_comm w (am_compose w (aq_comm w ml (ad_axis w pU)) mr pU) ar
  obtain ⟨_,RV,_⟩ := am_total w ar V
  obtain ⟨_,Rk,_⟩ := am_total w ar k
  obtain ⟨G,RH,_⟩ := am_total w ar H
  obtain ⟨_,Rb,_⟩ := am_total w ar b
  obtain ⟨_,tC⟩ := plus t C
  have Gk := bp_swap w (ag_distrib w (ag_distrib w mp mm mh ml) RV Rk rt)
    tC (ag_distrib w va RV RA RH)
  obtain ⟨_,CC⟩ := plus C C
  have dbl := bp_grid w tt CC (az_rotate w zC CC iC) tC tC
  obtain ⟨_,GG⟩ := plus G G
  have large := bp_grid w Gk Gk dbl GG (ag_distrib w kk Rk Rk Rb)
  -- Remove RH = R² + J, then R², then the common live factor R.
  have WJ := ag_distrib w sum RR rs RH
  have small := az_difference w large (bp_swap w three FJ WJ) GG
  have rest := an_swap w (az_difference w (an_swap w small) WW WJ)
  obtain ⟨Z,sb⟩ := plus S b
  obtain ⟨_,RZ,_⟩ := am_total w ar Z
  have eq := (am_cancel w nr RZ RR).mpr (grp.single (ag_distrib w sb rs Rb RZ) rest)
  exact (ag_rows w am_refl am_refl eq).mp sb

#print axioms bw_intercept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
