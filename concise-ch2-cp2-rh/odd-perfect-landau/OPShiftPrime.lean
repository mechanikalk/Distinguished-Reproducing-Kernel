import OPShiftCover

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


/-- The offset is paid only once at the chosen input and k times
    at the endpoint. -/
theorem op_shift_limit {F U W : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (af : IntrinsicSum Q a F U) (uk : am_mul Q e o U k W)
    (jk : Within Q e o j k) (fj : am_mul Q e o F j h)
    (ah : IntrinsicSum Q a h x) : Within Q e o x W := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,_,ak⟩ := cd_mul w ha hk
  obtain ⟨T,_,fk⟩ := cd_mul w hF hk
  obtain ⟨P',at'⟩ := plus a T
  have lt := ad_right w (an_group w) af ak fk uk
  have al := op_isolate_gap w hk nk ha (aq_comm w ak (cd_axis w hk))
  have xP := (op_shift w ah at').mpr (op_within_mul w hF jk fj fk)
  have pw := (op_shift w (an_swap w at') (an_swap w lt)).mpr al
  exact within_trans w xP pw

/-- A positive offset with coprime starting norm and stride, or
    with the square of that norm absorbed into the half stride.
    For each fixed even scale r the prime clears r(a+F)k on every
    sufficiently long scan a+Fj, 1 ≤ j ≤ k. -/
theorem op_shift_prime {F B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (bb : am_mul Q e o b b B) (safe : CountDvd Q e o B g ∨ CountCoprime Q e o b F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r) :
    ∃ U m Z, IntrinsicSum Q a F U ∧ am_mul Q e o r U m ∧
      rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ k, rc_count Q e o k → Within Q e o Z k →
        ∃ n j h x u z p, am_mul Q e o m k n ∧ OPResidueBand Q e o k j ∧
          am_mul Q e o F j h ∧ IntrinsicSum Q a h x ∧ am_mul Q e o x x u ∧
          IntrinsicSum Q u e z ∧ CountPrime Q e o p ∧ CountDvd Q e o p z ∧ Smaller Q e o n p := by
  have hF := count_mul w (rc_succ (count_one w) two) hg dg
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U,af⟩ := plus a F
  have hU := count_add w ha hF af
  have nU : ¬ SameRow Q U o := fun uo => na (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w hF) ((ag_rows w am_refl am_refl uo).mp af)).1
  obtain ⟨m,hm,ru⟩ := cd_mul w hr hU
  obtain ⟨Z,hZ,nZ,all⟩ := op_shift_cover w two three four hm (aq_live w ru nr nU)
  refine ⟨U,m,Z,af,ru,hZ,nZ,?_⟩
  intro k hk low
  obtain ⟨i,D',A,n,c,Y,V,nk,dk,fact,hA,ab,mk,hc,nc,ct,yy,va,cover⟩ := all k hk low
  refine ⟨n,?_⟩
  suffices ∃ j h x u z p, OPResidueBand Q e o k j ∧ am_mul Q e o F j h ∧
      IntrinsicSum Q a h x ∧ am_mul Q e o x x u ∧ IntrinsicSum Q u e z ∧
      CountPrime Q e o p ∧ CountDvd Q e o p z ∧ Smaller Q e o n p by
    obtain ⟨j,h,x,u,z,p,rest⟩ := this
    exact ⟨j,h,x,u,z,p,mk,rest⟩
  refine op_shift_cross w two three ha na aa ae hg ng dg bb safe hk dk fact hA ab
    (count_mul w hm hk mk) hc nc ct yy va cover hr nr dr ?_
  intro j h x hj jk fj ah
  obtain ⟨W,_,uk⟩ := cd_mul w hU hk
  obtain ⟨v,_,rx⟩ := cd_mul w hr (count_add w ha (count_mul w hF hj fj) ah)
  exact ⟨v,rx,op_within_mul w hr (op_shift_limit w hF ha hk nk af uk jk fj ah) rx (op_reassociate w ru uk mk)⟩

#print axioms op_shift_limit
#print axioms op_shift_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
