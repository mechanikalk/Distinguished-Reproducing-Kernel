import OPBatchLower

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

/-- Take the largest multiplicity on the closed interval of indices.
    A prime of the batch occurs in some entry, so the maximum cannot
    occur at zero, where the norm is the unit. -/
theorem op_batch_peak (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (prod : OPBatch Q e o d o m u) (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) :
    ∃ k x b c a A, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Within Q e o k m ∧
      am_mul Q e o d k x ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e c ∧
      rpow_at Q e o p a A ∧ CountDvd Q e o A c ∧ CountDvd Q e o p c ∧
      ∀ j y g n l L, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j m →
        am_mul Q e o d j y → am_mul Q e o y y g → IntrinsicSum Q g e n →
        rpow_at Q e o p l L → CountDvd Q e o L n → CountDvd Q e o L A := by
  let F : X → X → Prop := fun j l => ∃ y g n, am_mul Q e o d j y ∧ am_mul Q e o y y g ∧
    IntrinsicSum Q g e n ∧ CountMultiplicity Q e o p n l
  have all : ∀ j, rc_count Q e o j → ∃ l, F j l := by
    intro j hj
    obtain ⟨y,hy,dj⟩ := cd_mul w hd hj
    obtain ⟨g,hg,yy⟩ := cd_mul w hy hy
    obtain ⟨n,ge⟩ := (an_group w).reversible.toProbeSum.total g e
    obtain ⟨l,tl⟩ := tally_exists w (hit_weight w p) (rc_succ hg ge) (roc_live w hg ge)
    exact ⟨l,y,g,n,dj,yy,ge,tl⟩
  have counts : ∀ j l, rc_count Q e o j → F j l → rc_count Q e o l := by
    rintro j l _ ⟨_,_,_,_,_,_,tl⟩
    exact tally_output w (hit_weight w p) tl
  have single : ∀ j i l h, rc_count Q e o j → rc_count Q e o i →
      SameRow Q j i → F j l → F i h → SameRow Q l h := by
    rintro j i l h _ _ ji ⟨y,g,n,dj,yy,ge,tl⟩ ⟨z,t,s,di,zz,te,th⟩
    have yz := am_congr w dj di am_refl ji
    have gt := am_congr w yy zz yz yz
    have ns := (an_group w).single ((ag_rows w gt am_refl am_refl).mp ge) te
    exact tally_unique w (hit_weight w p) (tally_move w tl ns am_refl) th
  obtain ⟨k,a,hk,km,⟨x,b,c,dk,xx,be,ta⟩,top⟩ := op_peak_prefix w F all counts single hm
  obtain ⟨⟨A,pa,ac⟩,_⟩ := multiplicity_greatest w hp ta
  have best : ∀ j y g n l L, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j m →
      am_mul Q e o d j y → am_mul Q e o y y g → IntrinsicSum Q g e n →
      rpow_at Q e o p l L → CountDvd Q e o L n → CountDvd Q e o L A := by
    intro j y g n l L hj _ jm dj yy ge pl div
    have hy := count_mul w hd hj dj
    have hg := count_mul w hy hy yy
    obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) (rc_succ hg ge) (roc_live w hg ge)
    have ia := top j i hj jm ⟨y,g,n,dj,yy,ge,ti⟩
    have li := (multiplicity_power_test w hp ti pl).mp div
    exact (multiplicity_power_test w hp ((multiplicity_power w hp pa p).1 am_refl) pl).mpr
      (within_trans w li ia)
  obtain ⟨j,t,y,g,n,band,dt,oy,yy,ge,pn⟩ := op_batch_hit w hd (rc_null am_refl) prod hp pu
  have dj := am_move w dt am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w oy))
  have pA := best j y g n e p band.1 band.2.1 band.2.2 dj yy ge (rpow_one w (cd_axis w hp.1)) pn
  have pc := cd_trans w pA ac
  refine ⟨k,x,b,c,a,A,hk,?_,km,dk,xx,be,pa,ac,pc,best⟩
  intro ko
  have xo := (am_zero w dk).mpr (.inr ko)
  have bo := (am_zero w xx).mpr (.inr xo)
  obtain ⟨i,hi,pi⟩ := cd_move w pc am_refl (am_rev ((rc_add_zero w bo).mp (an_swap w be)))
  exact hp.2.2.1 (factor_one w hp.1 hi pi).1

#print axioms op_batch_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
