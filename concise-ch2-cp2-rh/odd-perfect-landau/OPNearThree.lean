import OPNearCancel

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

/-- An index in the block with the given divisor of its scaled norm. -/
def OPNearHit (Q : X → X → Prop) (e o F y z q a : X) : Prop :=
  rc_count Q e o a ∧ Smaller Q e o y a ∧ Within Q e o a z ∧
    ∃ x u n, am_mul Q e o F a x ∧ am_mul Q e o x x u ∧
      IntrinsicSum Q u e n ∧ CountDvd Q e o q n

variable {F J : X}

/-- Every positive index gap in the block divides the stride. -/
theorem op_near_gap (w : rw_marked Q e o f M D P)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (ha : OPNearHit Q e o F y z q a)
    (hb : OPNearHit Q e o F y z q b) (ab : ¬ SameRow Q a b) :
    ∃ i, rc_count Q e o i ∧ CountDvd Q e o i F ∧ (IntrinsicSum Q a i b ∨ IntrinsicSum Q b i a) := by
  obtain ⟨i,hi,gap⟩ := rc_distance w ha.1 hb.1
  refine ⟨i,hi,?_,gap⟩
  have step {x v : X} (yx : Smaller Q e o y x) (vz : Within Q e o v z)
      (xv : ¬ SameRow Q x v) (xi : IntrinsicSum Q x i v) : CountDvd Q e o i F := by
    obtain ⟨m,hm,_,ym⟩ := yx
    obtain ⟨k,mi⟩ := (an_group w).reversible.toProbeSum.total m i
    have kj := (op_shift w (az_rotate w ym mi xi) yj).mp vz
    exact cover i hi (fun io => xv ((rc_add_zero w io).mp xi))
      (within_trans w ⟨m,hm,an_swap w mi⟩ kj)
  exact gap.elim (step ha.2.1 hb.2.2.1 ab) (step hb.2.1 ha.2.2.1 (fun ba => ab (am_rev ba)))

/-- Each shared divisor passes intact to the index sum. -/
theorem op_near_pair (w : rw_marked Q e o f M D P) (hF : rc_count Q e o F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (hq : rc_count Q e o q)
    (ha : OPNearHit Q e o F y z q a) (hb : OPNearHit Q e o F y z q b)
    (ab : ¬ SameRow Q a b) (sum : IntrinsicSum Q a b s) : CountDvd Q e o q s := by
  obtain ⟨i,hi,div,gap⟩ := op_near_gap w cover yj ha hb ab
  obtain ⟨x,u,n,fa,xx,ue,qn⟩ := ha.2.2.2
  obtain ⟨v,l,m,fb,vv,le,qm⟩ := hb.2.2.2
  exact op_near_sum w hF hq ha.1 hb.1 fa xx ue qn fb vv le qm hi div gap sum

/-- Three distinct hits force the divisor into the gap between the
    last two indices, hence into the stride and the first input. -/
theorem op_near_three (w : rw_marked Q e o f M D P) (hF : rc_count Q e o F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (hq : rc_count Q e o q)
    (ha : OPNearHit Q e o F y z q a) (hb : OPNearHit Q e o F y z q b)
    (hc : OPNearHit Q e o F y z q c)
    (ab : ¬ SameRow Q a b) (ac : ¬ SameRow Q a c) (bc : ¬ SameRow Q b c) : SameRow Q q e := by
  obtain ⟨s,as'⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,at'⟩ := (an_group w).reversible.toProbeSum.total a c
  have qs := op_near_pair w hF cover yj hq ha hb ab as'
  have qt := op_near_pair w hF cover yj hq ha hc ac at'
  obtain ⟨i,hi,div,gap⟩ := op_near_gap w cover yj hb hc bc
  have qi : CountDvd Q e o q i := by
    rcases gap with bi|ci
    · exact cd_diff w hq hi qs qt (bezout_translate w bi as' at')
    exact cd_diff w hq hi qt qs (bezout_translate w ci at' as')
  obtain ⟨x,u,n,fa,xx,ue,qn⟩ := ha.2.2.2
  exact op_near_unit w (count_mul w hF ha.1 fa) xx ue hq
    (cd_trans w (cd_trans w qi div) ⟨a,ha.1,fa⟩) qn

#print axioms OPNearHit
#print axioms op_near_gap
#print axioms op_near_pair
#print axioms op_near_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
