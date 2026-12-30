import OPCubicUniform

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

/-- Above eight the residual multiplier cannot be nine. At that
    value the same two readings form the excluded ninefold cycle.
    Oddness then skips ten as well. -/
theorem op_raise_nine {A R Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k A) (power : DivisorRead Q e o A h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p) (hZ : rc_count Q e o Z)
    (zz : IntrinsicSum Q Z Z q) (pe : IntrinsicSum Q p e q)
    (uz : am_mul Q e o u Z R) (base : DivisorRead Q e o R j i)
    (au : am_mul Q e o A u i) (odd : ¬ CountDvd Q e o d R)
    (dr : ¬ CountDvd Q e o d r) (miss : ¬ CountDvd Q e o r R)
    (hu : rc_count Q e o u) (ou : ¬ CountDvd Q e o d u)
    (ll : IntrinsicSum Q l l y) (yu : Smaller Q e o y u)
    (tt : am_mul Q e o t t z) (zd : IntrinsicSum Q z d x) : Within Q e o x u := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hz := count_mul w ht ht tt
  have dl := (ri_double w two).mpr ll
  have ye := op_nona_eight w two three four tt dl
  obtain ⟨v,hv,zv⟩ := op_many_succ w yu ye
  have nv : ¬ SameRow Q v o := by
    intro vo
    have zu := (rc_add_zero w vo).mp zv
    have zZ := am_move w uz (am_rev zu) am_refl am_refl
    have zA := am_move w (aq_comm w au (cd_axis w hu)) (am_rev zu) am_refl am_refl
    have rt : ¬ SameRow Q r t := fun eq =>
      miss (cd_move w (cd_trans w ⟨t,ht,tt⟩ ⟨Z,hZ,zZ⟩) (am_rev eq) am_refl)
    obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total t d
    have tr := (op_odd_prime_gap w two three five hr dr).1
    have rd : ¬ CountDvd Q e o r d := fun hit =>
      read_no_back w ⟨e,one,am_one_live w,three⟩
        (within_trans w tr (divisor_within w hr.1 (roc_live w one two) hit))
    exact op_tri_cycle w two three four hr rd pow power hp bp hZ zz pe zZ base zA odd rt tt
  obtain ⟨m,ze⟩ := (an_group w).reversible.toProbeSum.total z e
  have dm := cd_add w ⟨l,rc_succ ht four,dl⟩ (cd_self w hd) (az_rotate w ye two ze)
  have mu := op_many_succ w (show Smaller Q e o z u from ⟨v,hv,nv,zv⟩) ze
  have strict := (op_bound w hu (rc_succ hz ze)).resolve_left
    (fun back => ou (cd_move w dm am_refl (count_bound_antisymm w mu back)))
  exact op_many_succ w strict (bezout_translate w two ze zd)

#print axioms op_raise_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
