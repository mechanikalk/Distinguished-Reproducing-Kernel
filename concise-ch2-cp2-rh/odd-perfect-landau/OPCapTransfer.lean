import OPCapBand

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

/-- A bound by K times the square of any dividing prime power
    transfers to the full power a. Cancelling a gives m ≤ K·a,
    hence a·v ≤ m+m ≤ a·(K+K) on the complementary reading. -/
theorem op_cap_transfer {K H Q' S R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K) (kk : IntrinsicSum Q K K H)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p j Q') (nj : ¬ SameRow Q j o) (qn : CountDvd Q e o Q' n)
    (qq : am_mul Q e o Q' Q' S) (ks : am_mul Q e o K S R) (nr : Within Q e o n R) :
    ∃ k a h b m i u v z y x, rpow_at Q e o p k a ∧ (¬ SameRow Q k o) ∧
      DivisorRead Q e o a h b ∧ am_mul Q e o a m n ∧ (¬ CountDvd Q e o p m) ∧
      DivisorRead Q e o m i u ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
      (¬ CountDvd Q e o p v) ∧ am_mul Q e o v a u ∧ IntrinsicSum Q m m z ∧
      am_mul Q e o v b z ∧ Within Q e o v H ∧ am_mul Q e o a a y ∧
      am_mul Q e o H y x ∧ Within Q e o n x := by
  obtain ⟨k,a,m,h,b,i,u,mult,full,am,free,first,base,_⟩ := op_split_read w hp read
  have ta := (multiplicity_power w hp full p).1 am_refl
  obtain ⟨ha,na⟩ := tally_input w ta
  have div := (multiplicity_power_test w hp ta pow).mpr ((multiplicity_power_test w hp mult pow).mp qn)
  have pa := cd_trans w ((multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nj) div
  have nk := (multiplicity_support w hp ta).mp pa
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have miss := ((op_missing_double w two hp full hm mm am pa free).mp odd).2
  obtain ⟨v,g,r,gcd,av,hg,ug,pg,rv⟩ := (op_completion w hp full base am read mm miss).mp perfect
  have hv := gcd.1
  have pv : ¬ CountDvd Q e o p v := fun hit => miss (cd_trans w hit gcd.2.1)
  have nv : ¬ SameRow Q v o := fun vo => pv (cd_zero w hp.1 vo)
  have vb := aq_comm w (op_ratio_test w hp full first hu hv av hg ug pg rv) (cd_axis w hv)
  have hH := count_add w hK hK kk
  obtain ⟨y,hy,aa⟩ := cd_mul w ha ha
  obtain ⟨l,hl,yK⟩ := cd_mul w hy hK
  obtain ⟨x,_,yH⟩ := cd_mul w hy hH
  have hq := op_period_power_count w hp.1 pow
  have qa := divisor_within w hq na div
  have sy := op_mul_limits w ha hq qa qa qq aa
  have nl := within_trans w nr (op_within_mul w hK sy ks (aq_comm w yK (cd_axis w hK)))
  have nx := within_trans w nl (show Within Q e o l x from ⟨l,hl,ag_distrib w kk yK yK yH⟩)
  refine ⟨k,a,h,b,m,i,u,v,z,y,x,full,nk,first,am,free,base,hv,nv,pv,
    aq_comm w av (cd_axis w hv),mm,vb,?_,aa,aq_comm w yH (cd_axis w hH),nx⟩
  obtain ⟨t,ht,aK⟩ := cd_mul w ha hK
  obtain ⟨j',_,aH⟩ := cd_mul w ha hH
  have mt := op_limit_cancel w ha na hm ht am (op_reassociate w aa aK yK) nl
  exact op_limit_cancel w ha na hv hH av aH
    (within_trans w ⟨g,hg,ug⟩ (op_limit_add w mt mt mm (ag_distrib w kk aK aK aH)))

#print axioms op_cap_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
