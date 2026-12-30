import OPBatchHit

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

/-- A prime above the last input cannot occur both at that input and
    in the preceding product. The evenness of both inputs fixes the sign. -/
theorem op_batch_disjoint (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (da : CountDvd Q e o d a)
    (hb : rc_count Q e o b) (db : CountDvd Q e o d b) (old : OPBatch Q e o a b i v)
    (ij : IntrinsicSum Q i e j) (aj : am_mul Q e o a j k) (bk : IntrinsicSum Q b k x)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p) (ps : CountDvd Q e o p s) :
    ¬ CountDvd Q e o p v := by
  intro pv
  obtain ⟨t,r,z,g,h,band,at',br,zz,ge,ph⟩ := op_batch_hit w ha hb old hp pv
  have hj := rc_succ (op_batch_live w ha hb old).1 ij
  have hx := count_add w hb (count_mul w ha hj aj) bk
  have hz := count_add w hb (count_mul w ha band.1 at') br
  have dx := cd_add w db (cd_trans w da ⟨j,hj,aj⟩) bk
  have dz := cd_add w db (cd_trans w da ⟨t,band.1,at'⟩) br
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    have hd := rc_succ (count_one w) two
    obtain ⟨u,hu,du⟩ := cd_diff w hd (count_one w)
      (cd_trans w dx ⟨x,hx,xx⟩) (cd_trans w dp ps) ce
    have de := (factor_one w hd hu du).1
    exact am_one_live w (rc_injective w two
      (((an_group w).reversible.toProbeSum.zero (ra_origin w)) e).1 de)
  have zx := (op_shift w br bk).mpr (op_within_mul w ha ((op_band_remove w ij).mp band).1.2.2 at' aj)
  obtain ⟨l,hl,zl⟩ := id zx
  have zp := (op_bound w hp.1 hz).resolve_left (fun pz =>
    read_no_back w xp (within_trans w pz zx))
  have eq := op_ordered_roots w hp odd hz dz zp zz ge ph hx dx xp xx ce ps hl zl
  have rk := (an_group w).cancel br bk eq
  have same := (am_cancel w na at' aj).mpr rk
  exact ((op_band_remove w ij).mp band).2 same

#print axioms op_batch_disjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
