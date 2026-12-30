import OPCloseCover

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


/-- When k vanishes modulo F, the next gap has the same residue u.
    The next factor advances by twice that residue. -/
theorem op_close_stride {F : X} (w : rw_marked Q e o f M D P)
    (hF : CountPrime Q e o F) (hp : rc_count Q e o p)
    (hr : rc_count Q e o r)
    (fk : CountDvd Q e o F k) (ur : CongruentCount Q e o F u r)
    (uu : IntrinsicSum Q u u v) (rs : IntrinsicSum Q r k s)
    (pr : IntrinsicSum Q p r x) (xs : IntrinsicSum Q x s q) :
    CongruentCount Q e o F u s ∧ ∃ z, IntrinsicSum Q p v z ∧
      CongruentCount Q e o F z q := by
  obtain ⟨i,hi,fi⟩ := fk
  have us := residue_trans w hF.1 ur (residue_add_multiple w hr hF.1 hF.2.1 hi fi rs)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,rj⟩ := plus r s
  obtain ⟨z,pv⟩ := plus p v
  have vj := residue_add w hF.1 hF.2.1 ur us uu rj
  exact ⟨us,z,pv,residue_add_right w hF.1 hF.2.1 vj hp (an_swap w pv)
    (an_swap w (az_rotate w pr rj xs))⟩

/-- If five divides k, it misses the root r. Otherwise, provided
    five misses p, the root cannot represent two modulo five. -/
theorem op_close_unit {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (fp : ¬ CountDvd Q e o F p)
    (hr : rc_count Q e o r) (hk : rc_count Q e o k)
    (rr : am_mul Q e o r r c) (ce : IntrinsicSum Q c e b)
    (pk : am_mul Q e o p k b) :
    (CountDvd Q e o F k → ¬ CountDvd Q e o F r) ∧
      ((¬ CountDvd Q e o F k) → ¬ CongruentCount Q e o F r d) := by
  have hF := op_five_prime w two three four five
  constructor
  · intro fk fr
    have fb := cd_trans w fk ⟨p,hp.1,aq_comm w pk (cd_axis w hk)⟩
    exact hF.2.2.1 ((op_column_omit w hr fr rr ce).1 F hF.1 (cd_self w hF.1) fb)
  intro miss rd
  have cl := residue_mul w hF.1 hF.2.1 rd rd rr (op_four w two three four)
  have bf := residue_add_right w hF.1 hF.2.1 cl (count_one w) ce five
  have fb := residue_dvd_transport w hF.1 (residue_symm bf) (cd_self w hF.1)
  exact miss ((count_euclid w hF hp.1 hk pk fb).resolve_left fp)

#print axioms op_close_stride
#print axioms op_close_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
