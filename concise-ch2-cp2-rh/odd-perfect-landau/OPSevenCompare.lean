import OPSevenBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Three copies of the strict geometric bound give
    6pj < 9A. Compare with jv and cancel j. -/
theorem op_seven_compare {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (six : IntrinsicSum Q t t i)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (tt : am_mul Q e o t t N) (na : am_mul Q e o N a c)
    (low : Within Q e o c u) (ip : am_mul Q e o i p z) : Smaller Q e o z v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hz := count_mul w (count_add w ht ht six) hp.1 ip
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨g,hg,db⟩ := cd_mul w hd hb
  obtain ⟨m,_,tg⟩ := cd_mul w ht hg
  obtain ⟨l,_,ta⟩ := cd_mul w ht ha
  have ib := am_compose w (aq_comm w ((ri_double w two).mpr six) (cd_axis w ht)) db tg
  have zj := am_compose w ip pj ib
  have mc := op_growth_three_scale w ht (roc_live w hd three)
    (op_power_odd_bound w two three hr odd pow power db ta) tg (op_reassociate w tt ta na)
  exact (op_bound w hv hz).resolve_left fun vz =>
    read_no_back w mc (within_trans w low (op_within_mul w hj vz jv (aq_comm w zj (cd_axis w hj))))

/-- A larger odd multiple than seven copies contains at least nine. -/
theorem op_seven_next {S N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q t l S)
    (ha : rc_count Q e o a) (av : CountDvd Q e o a v) (ov : ¬ CountDvd Q e o d v)
    (sa : am_mul Q e o S a b) (tt : am_mul Q e o t t N) (na : am_mul Q e o N a c)
    (low : Within Q e o b v) (diff : ¬ SameRow Q b v) : Within Q e o c v := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨g,hg,bg⟩ := low
  have ag := cd_diff w ha hg ⟨S,count_add w ht (rc_succ ht four) seven,aq_comm w sa (cd_axis w ha)⟩ av bg
  have ng : ¬ SameRow Q g o := fun go => diff ((rc_add_zero w go).mp bg)
  obtain ⟨u,_,da⟩ := cd_mul w hd ha
  have it := ad_right w (an_group w) three ((ri_double w two).mpr six) am_one_left tt
  have sd := bezout_translate w (an_swap w three) (bezout_translate w four six seven) it
  refine (op_shift w (ad_right w (an_group w) sd sa da na) bg).mpr
    (op_twice w ha ng ag ?_ ((ri_double w two).mp da))
  intro ga
  obtain ⟨y,hy,la⟩ := cd_mul w (rc_succ ht four) ha
  obtain ⟨n,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have se := bezout_translate w four (an_swap w seven) ll
  obtain ⟨z,_,nz⟩ := cd_mul w (count_add w (rc_succ ht four) (rc_succ ht four) ll) ha
  have zv := (an_group w).single (ad_right w (an_group w) se sa am_one_left nz) ((ag_rows w am_refl ga am_refl).mp bg)
  exact ov ⟨y,hy,am_move w ((ri_double w two).mpr (ad_right w (an_group w) ll la la nz))
    am_refl am_refl zv⟩

#print axioms op_seven_compare
#print axioms op_seven_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
