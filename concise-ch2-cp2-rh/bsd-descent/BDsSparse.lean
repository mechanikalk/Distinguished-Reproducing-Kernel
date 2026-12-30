import BDsDensity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k r : X}

/-- Cover the requested prefix and the one needed at twice the magnification.
    Rounding up by one period costs at most a second copy of the endpoint. -/
theorem bds_sparse (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o r t ∧
      ∀ n u v, rc_count Q e o n → Within Q e o t n →
        BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n u →
        am_mul Q e o k u v → Within Q e o v n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  obtain ⟨b,hb,small⟩ := bds_density w hj
  obtain ⟨a,br⟩ := plus b r
  obtain ⟨t,ht,nt,all⟩ := count_common_multiple w (count_add w hb hr br)
  have cover : BACovers Q e o b t :=
    fun i hi ni ib => all i hi ni (within_trans w ib ⟨r,hr,br⟩)
  refine ⟨t,ht,nt,fun i hi ni ir => all i hi ni (within_trans w ir ⟨b,hb,an_swap w br⟩),?_⟩
  intro n u v hn tn read ku
  obtain ⟨q,s,hq,hs,⟨d,hd,_,sd⟩,z,tq,zs⟩ := residue_exists w hn ht nt
  obtain ⟨i,qi⟩ := plus q e
  have hi := rc_succ hq qi
  obtain ⟨m,hm,it⟩ := cd_mul w hi ht
  have zt := ad_right w grp qi (aq_comm w tq (cd_axis w hq)) am_one_left it
  have nm : Within Q e o n m := ⟨d,hd,defect_assoc w zs sd zt⟩
  obtain ⟨l,nn⟩ := plus n n
  have ml := bds_harmonic_add w ⟨s,hs,zs⟩ tn zt nn
  have data := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨x,base⟩ := bo_exists w data (rc_null am_refl) ht
  obtain ⟨y,full⟩ := bo_exists w data (rc_null am_refl) hm
  obtain ⟨hu,uy⟩ := bds_mono w ht nt hn hm nm read full
  have ix := bds_period w ht nt hi it base full
  obtain ⟨c,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨p,ic,_⟩ := am_total w (cd_axis w hi) c
  have pm := be_mono w hi (small t x c ht nt cover base jx) ic it
  obtain ⟨h,_,ju⟩ := cd_mul w hj hu
  have hp := be_mono w hj uy ju (packet_commute w ix jx ic)
  obtain ⟨two,ee⟩ := plus e e
  exact be_order w (rc_succ (count_one w) ee) (ri_two_live w ee) (count_mul w hk hu ku) hn
    ((ri_double w ee).mpr (ad_right w grp kk ku ku ju)) ((ri_double w ee).mpr nn)
    (within_trans w hp (within_trans w pm ml))

#print axioms bds_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
