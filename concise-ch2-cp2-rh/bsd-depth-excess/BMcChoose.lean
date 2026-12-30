import BMcChoose1

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {F G H : X → X → Prop}

/-- Apply the eventual estimate at a whole number of periods and
    cancel that number to get the estimate on the first period. -/
theorem bmc_period (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hk : rc_count Q e o k) :
    ∃ t x z, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BSpAvoid Q e o s t ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x ∧
      am_mul Q e o k x z ∧ Within Q e o z t := by
  obtain ⟨t,b,ht,nt,clean,hb,late⟩ := bcv_sparse w hk hs ns
  obtain ⟨j,bj⟩ := (an_group w).reversible.toProbeSum.total b e
  have hj := rc_succ hb bj
  obtain ⟨n,hn,jt⟩ := cd_mul w hj ht
  have bn := within_trans w ⟨e,count_one w,bj⟩
    (be_mono w hj (be_pos w ht nt) (am_one_right w (cd_axis w hj)) jt)
  have data := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨x,base⟩ := bo_exists w data (rc_null am_refl) ht
  obtain ⟨y,full⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨z,hz,kx⟩ := cd_mul w hk (bge_scan w ht nt base).1
  obtain ⟨v,ky,_⟩ := am_total w (cd_axis w hk) y
  have jy := bds_period w ht nt hj jt base full
  exact ⟨t,x,z,ht,nt,clean,base,kx,be_order w hj (roc_live w hb bj) hz ht
    (packet_commute w kx jy ky) jt (late n y v hn bn full ky)⟩

/-- At a prime the two readings are the same original entry plus
    their respective depths. If both vanished the depths would agree. -/
theorem bmc_either (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (unit : F e e) (path : BORepeat Q e o F i G) (other : BORepeat Q e o F j H)
    (diff : ¬ SameRow Q i j) (hp : CountPrime Q e o p) :
    (∀ v, G p v → ¬ SameRow Q v o) ∨ (∀ v, H p v → ¬ SameRow Q v o) := by
  have data := (bo_layer w src path).2
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  rcases hs_row_cases w x o with xo|nx
  · obtain ⟨u,pu⟩ := src.1 p hp.1 hp.2.1
    exact .inr (fun v pv vo => diff ((an_group w).cancel
      (bo_prime w src unit path hp pu px) (bo_prime w src unit other hp pu pv)
      (am_trans xo (am_rev vo))))
  exact .inl (fun v pv vo => nx (am_trans (data.2.2 p p x v hp.1 hp.2.1 am_refl px pv) vo))

/-- Start with a saving of k squared away from the prescribed support.
    The product of the two period counts forces a saving of k on at
    least one factor, all of whose primes are live at the same depth. -/
theorem bmc_choose (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (unit : F e e) (path : BORepeat Q e o F i G) (other : BORepeat Q e o F j H)
    (diff : ¬ SameRow Q i j) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hk : rc_count Q e o k) :
    ∃ t m z, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧ am_mul Q e o k m z ∧
      Within Q e o z t ∧ BSpAvoid Q e o s t ∧
      ((∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ v, G p v → ¬ SameRow Q v o) ∨
       (∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ v, H p v → ¬ SameRow Q v o)) := by
  obtain ⟨l,hl,kk⟩ := cd_mul w hk hk
  obtain ⟨t,m,z,ht,nt,clean,scan,lm,zt⟩ := bmc_period w hs ns hl
  obtain ⟨a,b,x,y,ha,na,hb,nb,ab,xy,left,right,g,h⟩ :=
    bmc_split w (bo_layer w src path).2 (bo_layer w src other).2
      (fun _ => bmc_either w src unit path other diff) ht nt m scan
  obtain ⟨hx,nx⟩ := bge_scan w ha na left
  obtain ⟨hy,ny⟩ := bge_scan w hb nb right
  obtain ⟨u,hu,kx⟩ := cd_mul w hk hx
  rcases bsp_compare w hu (.inl ha) with ua|⟨c,hc,_,ac⟩
  · exact ⟨a,x,u,ha,na,hx,nx,left,kx,ua,
      fun p hp pa => clean p hp (cd_trans w pa ⟨b,hb,ab⟩),.inl g⟩
  obtain ⟨v,hv,ky⟩ := cd_mul w hk hy
  obtain ⟨d,_,av⟩ := cd_mul w ha hv
  have uv := bop_grid w kk xy kx ky lm
  have dz := be_mono w hv ⟨c,hc,ac⟩ (aq_comm w av (cd_axis w hv)) (aq_comm w uv (cd_axis w hv))
  exact ⟨b,y,v,hb,nb,hy,ny,right,ky,be_order w ha na hv hb av ab (within_trans w dz zt),
    fun p hp pb => clean p hp (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩),.inr h⟩

#print axioms bmc_period
#print axioms bmc_either
#print axioms bmc_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
