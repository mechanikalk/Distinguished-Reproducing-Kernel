import BQCell
import CountFixedRoot
import BHCBase
import BHOrder
import BHRatio
import BPGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c n p x y u : X}

/-- On one abscissa, the prime divides the gap or the sum of the
    two ordinates. The strict remainder bounds fix the possible rows. -/
theorem bq_roots (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (hu : rc_count Q e o u)
    (yp : Smaller Q e o y p) (up : Smaller Q e o u p)
    (left : BQPoint Q e o p c x y) (right : BQPoint Q e o p c x u) :
    SameRow Q y u ∨ IntrinsicSum Q y u p := by
  have grp := an_group w
  obtain ⟨a,⟨i,xx,xi⟩,_⟩ := denominator_cube w (cd_axis w hx)
  obtain ⟨b,ac⟩ := grp.reversible.toProbeSum.total a c
  have read {v : X} (pt : BQPoint Q e o p c x v) :
      ∃ d, am_mul Q e o v v d ∧ CongruentCount Q e o p b d := by
    obtain ⟨l,m,d,⟨j,xj,xl⟩,lc,vv,con⟩ := pt
    have al := am_congr w xi xl am_refl (am_congr w xx xj am_refl am_refl)
    have mb := grp.single lc ((ag_rows w al am_refl am_refl).mp ac)
    have same := residue_of_row w hp.1 hp.2.1 (residue_counts w hp.1 con).1 mb
    exact ⟨d,vv,residue_trans w hp.1 (residue_symm same) con⟩
  obtain ⟨d,yy,bd⟩ := read left
  obtain ⟨h,uu,bh⟩ := read right
  have dh := residue_trans w hp.1 (residue_symm bd) bh
  obtain ⟨s,yu⟩ := grp.reversible.toProbeSum.total y u
  have hs := count_add w hy hu yu
  obtain ⟨t,ht,gap⟩ := rc_distance w hy hu
  obtain ⟨z,hz,ts⟩ := cd_mul w ht hs
  have pz : CountDvd Q e o p z := by
    rcases gap with yt|ut
    · exact residue_gap_dvd w hp.1 hz (bp_square_gap w yy uu yu yt ts) dh
    exact residue_gap_dvd w hp.1 hz (bp_square_gap w uu yy (an_swap w yu) ut ts) (residue_symm dh)
  rcases count_euclid w hp ht hs ts pz with ⟨k,hk,pk⟩|⟨k,hk,pk⟩
  · apply Or.inl
    apply residue_small_eq w hp.1 hy hu yp up
    rcases gap with yt|ut
    · exact residue_add_multiple w hy hp.1 hp.2.1 hk pk yt
    exact residue_symm (residue_add_multiple w hu hp.1 hp.2.1 hk pk ut)
  rcases rc_cases hk with ko|⟨g,hg,ge⟩
  · have so := (am_zero w pk).mpr (.inr ko)
    obtain ⟨yo,uo⟩ := ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl so).mp yu)
    exact .inl (am_trans yo (am_rev uo))
  obtain ⟨m,hm,pg⟩ := cd_mul w hp.1 hg
  have pm := an_swap w (ag_distrib w ge pg (am_one_right w (cd_axis w hp.1)) pk)
  obtain ⟨r,hr,_,yr⟩ := yp
  have rm := an_swap w (az_difference w pm yu yr)
  have ru := residue_small_eq w hp.1 hr hu (bh_then w ⟨m,hm,rm⟩ up) up
    (residue_add_multiple w hr hp.1 hp.2.1 hg pg rm)
  exact .inr ((ag_rows w am_refl ru am_refl).mp yr)

/-- At x+2=p the recovered trace factorization makes x³+8 a
    multiple of p. Only the blank ordinate can square to that residue. -/
theorem bq_blank (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (left : BQPoint Q e o p c x y) (two : IntrinsicSum Q e e n)
    (cube : hs_cube Q e o n c) (xn : IntrinsicSum Q x n p) : SameRow Q y o := by
  have grp := an_group w
  obtain ⟨k,b,d,xk,kc,yy,con⟩ := left
  obtain ⟨q,nq⟩ := grp.reversible.toProbeSum.total n e
  have hq := rc_succ (rc_succ (count_one w) two) nq
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  have wa := bh_diff w (count_one w) hx ea
  obtain ⟨z,aa,_⟩ := am_total w (am_star_axis w (whole_real w wa)) a
  obtain ⟨t,qz⟩ := grp.reversible.toProbeSum.total q z
  have ht := count_add w hq (whole_square w wa aa) qz
  obtain ⟨m,_,pt⟩ := cd_mul w hp.1 ht
  have mb := grp.single (bsd_factor w two nq cube ea xn xk aa qz pt) kc
  have pd := residue_dvd_transport w hp.1 con ⟨t,ht,am_move w pt am_refl am_refl mb⟩
  obtain ⟨v,hv,pv⟩ := (bhc_square w hp hy yy).mp pd
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  exact residue_small_eq w hp.1 hy (rc_null am_refl) yp ⟨p,hp.1,hp.2.1,(zero p).1⟩
    (residue_symm (residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hv pv (zero y).1))

#print axioms bq_roots
#print axioms bq_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
