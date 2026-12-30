import OPCleanTest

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

variable {F C : X}

/-- No positive gap in the block can contain a divisor
    strictly larger than its width. -/
theorem op_clean_thin_gap (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o C) (mc : Smaller Q e o m C)
    (ym : IntrinsicSum Q y m z) (ha : OPNearHit Q e o F y z C a)
    (hb : OPNearHit Q e o F y z C b) (ab : ¬ SameRow Q a b) :
    ∃ i, rc_count Q e o i ∧ (¬ CountDvd Q e o C i) ∧
      (IntrinsicSum Q a i b ∨ IntrinsicSum Q b i a) := by
  obtain ⟨i,hi,gap⟩ := rc_distance w ha.1 hb.1
  refine ⟨i,hi,?_,gap⟩
  have step {x v : X} (yx : Smaller Q e o y x) (vz : Within Q e o v z)
      (xv : ¬ SameRow Q x v) (xi : IntrinsicSum Q x i v) : ¬ CountDvd Q e o C i := by
    obtain ⟨t,ht,_,yt⟩ := yx
    obtain ⟨k,ti⟩ := (an_group w).reversible.toProbeSum.total t i
    have km := (op_shift w (az_rotate w yt ti xi) ym).mp vz
    have ni : ¬ SameRow Q i o := fun io => xv ((rc_add_zero w io).mp xi)
    exact fun ci => read_no_back w mc (within_trans w (divisor_within w hc ni ci)
      (within_trans w ⟨t,ht,an_swap w ti⟩ km))
  exact gap.elim (step ha.2.1 hb.2.2.1 ab) (step hb.2.1 ha.2.2.1 (fun ba => ab (am_rev ba)))

/-- A prime missing two and the larger input cannot divide
    both the gap and the sum of the two inputs. -/
theorem op_clean_thin_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pc : CountPrime Q e o c)
    (cd : ¬ CountDvd Q e o c d) (hv : rc_count Q e o v) (cv : ¬ CountDvd Q e o c v)
    (xk : IntrinsicSum Q x k v) (xv : IntrinsicSum Q x v t)
    (ck : CountDvd Q e o c k) : ¬ CountDvd Q e o c t := by
  intro ct
  obtain ⟨g,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have cg := cd_add w ct ck (bezout_translate w xk (an_swap w xv) vv)
  exact (count_euclid w pc (rc_succ (count_one w) two) hv ((ri_double w two).mpr vv) cg).elim cd cv

#print axioms op_clean_thin_gap
#print axioms op_clean_thin_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
