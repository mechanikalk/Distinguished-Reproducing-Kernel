import OPDoubleGrowth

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

/-- The second multiplier would reverse the two scans and put
    the factor of two on the reading of m. -/
theorem op_double_scan (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (big : Within Q e o d k)
    (oa : ¬ CountDvd Q e o d a) (power : DivisorRead Q e o a h z) (mz : SameRow Q m z)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m) :
    ¬ IntrinsicSum Q a a u := by
  intro aa
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨f',five⟩ := plus l e
  obtain ⟨s,r,y,i,b,g,c,v,hs,sl,sr,hy,yy,pb,se,db,pg,rest,va⟩ :=
    op_double_split w two three four hp odd pow oa base om ((ri_double w two).mpr aa)
  have hr := count_mul w hy hy yy
  have sz := am_move w sr am_refl am_refl mz
  have sm : CountDvd Q e o s z := ⟨r,hr,sz⟩
  have rm : CountDvd Q e o r m := ⟨s,hs.1,aq_comm w sr (cd_axis w hr)⟩
  have no : ¬ CountDvd Q e o d r := fun dr => om (cd_trans w dr rm)
  have nk : ¬ SameRow Q k o := by
    intro ko
    obtain ⟨z,hz,dz⟩ := big
    exact (roc_live w (count_one w) two) (ro_proper w (roc_nonnegative w hd)
      (roc_nonnegative w hz) ((ag_rows w am_refl am_refl ko).mp dz)).1
  have pa := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
  have root := op_double_turn w hp pow pa power hy yy hs.1 sz se pg
  have pe := op_odd_divisor_class w two three four hp.1 odd root
  have fp := op_turn_size w two three four five hp pe
  obtain ⟨q,ke⟩ := plus k e
  have hq := rc_succ (rpow_count pow) ke
  have nq := roc_live w (rpow_count pow) ke
  obtain ⟨x,hx,qq⟩ := cd_mul w hq hq
  have rx := divisor_within w hr (aq_live w qq nq nq)
    (op_square_cycle w two hp pow rest va power (cd_move w rm am_refl mz) no hy yy ke qq)
  obtain ⟨z',_,dz,_⟩ := rpow_total w (cd_axis w hd) hq
  obtain ⟨n,hn,ts⟩ := cd_mul w ht hs.1
  obtain ⟨i',hi',_,ni⟩ := op_double_period w two three four hs sl hp pb se db pow power sm big ke dz ts
  obtain ⟨a',_,ta⟩ := cd_mul w ht (count_read_counts w power.2).1
  obtain ⟨b',zx,_⟩ := am_total w (rpow_axis w dz) x
  obtain ⟨c',_,nr⟩ := cd_mul w hn hr
  obtain ⟨d',_,nx⟩ := cd_mul w hn hx
  have tm := op_reassociate w ts sz nr
  have ac := op_within_mul w ht (op_sum_bound w power) ta tm
  have cd := op_within_mul w hn rx nr nx
  have db' := op_target_bound w hx ⟨i',hi',ni⟩ nx zx
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  exact read_no_back w (op_double_growth w two three four five hp.1 fp pow ke dz qq zx ta big)
    (within_trans w ac (within_trans w cd db'))

#print axioms op_double_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
