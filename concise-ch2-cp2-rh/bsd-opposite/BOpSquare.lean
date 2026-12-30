import BIvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f A B h i p b x y : X}

/-- With a the original prime reading, each divisor pass preserves
    a G(p) ≤ G(p²) + p. The left side increases by a and the right
    side by the new prime reading. At a blank prime this supplies
    the missing lower bound on the negative square. -/
theorem bop_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p b) (px : G p x) (xo : SameRow Q x o)
    (by' : G b y) (neg : Smaller Q e o y o) : Box Q e o y p := by
  have law := bu_law w hA hB hh
  have src := bu_data w law
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have rp := cd_axis w hp.1
  have hb := count_mul w hp.1 hp.1 pp
  have nb := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  have bound : ∀ u v, G p u → G b v → ∃ z s, am_mul Q e o a u z ∧
      IntrinsicSum Q v p s ∧ Within Q e o a u ∧ Within Q e o z s := by
    refine (path (fun _ H => BOData Q e o H ∧ H e e ∧
      ∀ u v, H p u → H b v → ∃ z s, am_mul Q e o a u z ∧
        IntrinsicSum Q v p s ∧ Within Q e o a u ∧ Within Q e o z s) ?_ ?_).2.2
    · intro _ _
      refine ⟨src,one,?_⟩
      intro u v pu bv
      obtain ⟨l,z,pe,au,vl⟩ := be_column_pair w law hp keep pa (count_one w)
        (am_one_right w rp) pp one pu bv
      have lp := am_congr w pe (am_one_right w rp) am_refl am_refl
      have eq := src.2.2 p p a u hp.1 hp.2.1 am_refl pa pu
      exact ⟨z,z,au,(ag_rows w am_refl lp am_refl).mp vl,
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩,bo_inside w⟩
    rintro _ _ H ⟨data,unit,ih⟩ _
    have start : BODiv Q e o H e e := bo_initial w (cd_self w (count_one w)) unit
    refine ⟨bo_repeat_data w data,start,?_⟩
    intro u v pu bv
    obtain ⟨c,pc⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨d,bd⟩ := data.1 b hb nb
    obtain ⟨z,s,ac,dp,le,gap⟩ := ih c d pc bd
    have cu := an_swap w (bv_power w data hp (rpow_zero rp) (am_one_right w rp) start pc pu)
    have dv := an_swap w (bv_power w data hp (rpow_one w rp) pp pu bd bv)
    have lower := within_trans w le ⟨e,count_one w,cu⟩
    have ra := ad_axis w ac
    obtain ⟨r,au,_⟩ := am_total w ra u
    have za := ag_distrib w cu ac (am_one_right w ra) au
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨t,vp⟩ := plus v p
    obtain ⟨m,sa⟩ := plus s a
    have su := bp_swap w dv vp dp
    refine ⟨r,t,au,vp,lower,within_trans w (b:=m) ?_ ?_⟩
    · obtain ⟨j,hj,zj⟩ := gap
      exact ⟨j,hj,bp_swap w zj sa za⟩
    obtain ⟨k,hk,ak⟩ := lower
    exact ⟨k,hk,defect_assoc w sa ak su⟩
  obtain ⟨z,s,ax,yp,_,d,hd,zd⟩ := bound x y px by'
  have zo := (am_zero w ax).mpr (.inr xo)
  obtain ⟨g,hg,_,yg⟩ := neg
  exact ⟨g,hg,be_skip w (an_swap w yg) (an_swap w yp)
    ⟨d,hd,(ag_rows w zo am_refl am_refl).mp zd⟩,.inr (an_swap w yg)⟩

#print axioms bop_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
