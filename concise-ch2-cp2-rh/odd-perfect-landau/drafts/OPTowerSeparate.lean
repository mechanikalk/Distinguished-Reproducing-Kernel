import OPTowerFinish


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


/-- The geometric identity gives a return at any nonzero
    divisor of the sum, with no primality condition on it. -/
theorem op_tower_hit (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j x)
    (read : DivisorRead Q e o x h b) (qx : am_mul Q e o q x g)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (ub : CountDvd Q e o u b) : CongruentCount Q e o u g e := by
  obtain ⟨m,hm,me⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨c,_,mb⟩ := cd_mul w hm (count_read_counts w read.2).2.2
  have ce := op_geometric w hq full read me qx mb
  obtain ⟨t,ht,ut⟩ := cd_trans w ub ⟨m,hm,aq_comm w mb (cd_axis w (count_read_counts w read.2).2.2)⟩
  exact residue_symm (residue_add_multiple w (count_one w) hu nu ht ut (an_swap w ce))

/-- If the sum on the smaller base is a power of r dividing
    the sum on the larger, the larger prime reaches at least
    the whole first sum, even if the second sum has other factors. -/
theorem op_tower_separate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (hz : CountPrime Q e o z) (nj : ¬ SameRow Q j o)
    (first : rpow_at Q e o q j x) (left : DivisorRead Q e o x h u)
    (ru : rpow_at Q e o r k u) (second : rpow_at Q e o z j y)
    (right : DivisorRead Q e o y i b) (ub : CountDvd Q e o u b)
    (qz : Smaller Q e o q z) : Within Q e o u z := by
  have hu := op_period_power_count w hr.1 ru
  have nu := op_pow_live w hr.2.1 ru
  have uu := cd_self w hu
  have hd := rc_succ (count_one w) two
  have rd : ¬ CountDvd Q e o r d := by
    rintro ⟨a,ha,ra⟩
    have ae := (factor_two w hr.1 ha two ra).resolve_left hr.2.2.1
    exact odd (cd_move w (cd_self w hd) am_refl
      (am_congr w ra (am_one_right w (cd_axis w hr.1)) am_refl ae))
  obtain ⟨s,je⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have sl := (op_focus_length w two hr odd ru hq oq first left nj uu je hl le).2.2
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have rs : ¬ CountDvd Q e o r s := fun h =>
    read_no_back w ⟨e,count_one w,am_one_live w,le⟩ (divisor_within w hr.1 nl (cd_trans w h sl))
  obtain ⟨g,_,qx⟩ := cd_mul w hq.1 (count_read_counts w left.2).1
  obtain ⟨a,_,zy⟩ := cd_mul w hz.1 (count_read_counts w right.2).1
  have hit := op_donor_power_hit w hr ru hq first left nj uu
  have ge := (op_power_hit w hq hr first left qx je).1.mpr (.inr hit)
  have ae := (op_power_hit w hz hr second right zy je).1.mpr (.inr (cd_trans w hit ub))
  have rz : ¬ CountDvd Q e o r z := by
    intro rz
    have ra := cd_trans w rz ⟨y,(count_read_counts w right.2).1,zy⟩
    obtain ⟨c,hc,rc'⟩ := residue_dvd_transport w hr.1 ae ra
    exact hr.2.2.1 (factor_one w hr.1 hc rc').1
  apply (op_bound w hu hz.1).resolve_right
  intro zu
  exact op_tower_exhaust w hr ru hq.1 hz.1 rs rz (rpow_succ first je qx) ge
    (op_tower_hit w hq first left qx hu nu uu)
    (fun _ _ => op_tower_band_unit w two hr rd ru hq first left nj uu je)
    (fun _ _ => op_tower_band w hq first left je hz qz zu)
    (rpow_succ second je zy) (op_tower_hit w hz second right zy hu nu ub)

#print axioms op_tower_hit
#print axioms op_tower_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
