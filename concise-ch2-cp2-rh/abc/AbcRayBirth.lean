import AbcRayJump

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

variable {Y V : X}

/-- A prime's first appearance is at a selected height divisible
    by that prime. The two inputs are the actual least rows. -/
def AbcRayBirth (Q : X → X → Prop) (e o j Y p : X) : Prop :=
  ∃ h c x y q, rc_count Q e o h ∧ IntrinsicSum Q h e c ∧ Within Q e o c Y ∧
    AbcEarlyHeight Q e o j c ∧ CountDvd Q e o p c ∧
    AbcFirstInput Q e o j h x ∧ AbcFirstInput Q e o j c y ∧
    (¬ CountDvd Q e o p x) ∧ rc_count Q e o q ∧ am_mul Q e o x q y ∧ CountDvd Q e o p q

theorem abc_ray_birth (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hY : rc_count Q e o Y)
    (first : AbcFirstInput Q e o j Y x) (hp : CountPrime Q e o p)
    (px : CountDvd Q e o p x) : AbcRayBirth Q e o j Y p := by
  refine rc_induct hY (fun c => ∀ z, AbcFirstInput Q e o j c z → CountDvd Q e o p z →
    AbcRayBirth Q e o j c p) ?_ ?_ x first px
  · intro c co z init pz
    have pass : AbcFirstPass Q e o j c e := by
      refine ⟨e,am_one_left,?_⟩
      rintro i hi ⟨u,hu,iu⟩ hit
      obtain ⟨_,_,_,_,_,_,_,pt,_⟩ := (abc_common_height w).mp hit
      exact ((abc_positive w pt).2.1 (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hu)
        ((ag_rows w am_refl am_refl co).mp iu)).1).elim
    obtain ⟨t,ht,pt⟩ := cd_trans w pz ((init.2.2 e (count_one w)).mp pass)
    exact (hp.2.2.1 (factor_one w hp.1 ht pt).1).elim
  intro h c hh prev hc y next py
  obtain ⟨a,old⟩ := abc_first_exists w hj hh
  rcases cd_decide w hp.1 old.1 with pa|miss
  · obtain ⟨i,b,u,v,q,hi,ib,bh,rest⟩ := prev a old pa
    exact ⟨i,b,u,v,q,hi,ib,within_trans w bh ⟨e,count_one w,hc⟩,rest⟩
  obtain ⟨_,g,d,q,_,gcd,hd,gd,hq,_,aq,test⟩ := abc_first_jump w hh hc old next
  have pq := (count_euclid w hp old.1 hq aq py).resolve_left miss
  have pick := (abc_quiet_decide w hj (rc_succ hh hc)).resolve_right (by
    intro no
    have qe := (test e e (count_one w) am_one_left).mpr (fun hit => (no hit).elim)
    obtain ⟨i,hi,pi⟩ := cd_trans w pq qe
    exact hp.2.2.1 (factor_one w hp.1 hi pi).1)
  obtain ⟨D',_,dd⟩ := cd_mul w hd hd
  have qd := (test d D' hd dd).mpr (fun _ => ⟨d,hd,dd⟩)
  have pc := cd_trans w (cd_trans w pq qd) ⟨g,gcd.1,aq_comm w gd (cd_axis w hd)⟩
  exact ⟨h,c,a,y,q,hh,hc,abc_within_self w c,pick,pc,old,next,miss,hq,aq,pq⟩

/-- The prime support can be read in either direction. -/
theorem abc_ray_support (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hY : rc_count Q e o Y)
    (first : AbcFirstInput Q e o j Y x) (hp : CountPrime Q e o p) :
    CountDvd Q e o p x ↔
      ∃ c, rc_count Q e o c ∧ Within Q e o c Y ∧ AbcEarlyHeight Q e o j c ∧ CountDvd Q e o p c := by
  constructor
  · intro px
    obtain ⟨_,c,_,_,_,hh,hc,cY,pick,pc,_⟩ := abc_ray_birth w hj hY first hp px
    exact ⟨c,rc_succ hh hc,cY,pick,pc⟩
  rintro ⟨c,hc,cY,pick,pc⟩
  obtain ⟨_,xx,all⟩ := (first.2.2 x first.1).mpr (cd_self w first.1)
  have pxx := cd_trans w pc (all c hc cY pick)
  exact (count_euclid w hp first.1 first.1 xx pxx).elim (fun h => h) (fun h => h)

/-- Any prime with this residue lies strictly above V. -/
theorem abc_ray_above (w : rw_marked Q e o f M D P) (hV : rc_count Q e o V)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o V p e) : Smaller Q e o V p := by
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nm : ¬ SameRow Q m o :=
    fun mo => hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  have vm := residue_gap_dvd w hV hm (an_swap w me) (residue_symm pe)
  exact pairing_below w me (divisor_within w hV nm vm)

#print axioms AbcRayBirth
#print axioms abc_ray_birth
#print axioms abc_ray_support
#print axioms abc_ray_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
