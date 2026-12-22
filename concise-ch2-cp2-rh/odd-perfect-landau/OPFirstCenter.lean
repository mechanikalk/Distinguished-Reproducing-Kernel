import OPReturnCenter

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

/-- At a first mark p the centers that work with their
    own image are exactly p times the divisors of the remaining
    factor. No other center beyond x is possible. -/
theorem op_first_center (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (even : CountEven Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (hr : rc_count Q e o r) (xr : Smaller Q e o x r) :
    OPSharedImage Q e o i x r r ↔
      ∃ j, rc_count Q e o j ∧ CountDvd Q e o j q ∧ am_mul Q e o p j r := by
  obtain ⟨k,hk,kk⟩ := id even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨k,hk,(ri_double w two).mpr kk⟩
  obtain ⟨hp,xp,_⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have test := op_shared_image w hi hx even xx ae hr xr hr
  constructor
  · intro hits
    have rn := (test.mp hits).1
    have nq : ¬ SameRow Q q o := fun qo =>
      roc_live w (count_mul w hx hx xx) ae ((am_zero w pq).mpr (.inr qo))
    have qx := (op_large w hx nx xx ae hp xp hq pq).1
    obtain ⟨j,hj,pj⟩ := (cd_decide w hp.1 hr).resolve_right fun miss =>
      read_no_back w xr (within_trans w (divisor_within w hr nq (op_peel w hp hq pq hr miss rn)) qx)
    exact ⟨j,hj,op_unscale w hp.2.1 hj pj pq rn,pj⟩
  rintro ⟨j,_,⟨l,hl,jl⟩,pj⟩
  exact test.mpr ⟨⟨l,hl,am_compose w pj jl pq⟩,cd_self w hr⟩

/-- The first mark itself works. Requiring its two later
    returns to belong to the original return's image is
    equivalent to agreement of the two rows. -/
theorem op_first_shared (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (even : CountEven Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p) :
    OPSharedImage Q e o i x p p ∧
      (OPSharedImage Q e o i x p n ↔ OPColumnReturn Q e i x p) := by
  obtain ⟨k,hk,kk⟩ := id even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨k,hk,(ri_double w two).mpr kk⟩
  obtain ⟨hp,xp,pn⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have hn := rc_succ (count_mul w hx hx xx) ae
  have ret := op_column_return w hi hx xx ae p
  exact ⟨(op_shared_image w hi hx even xx ae hp.1 xp hp.1).mpr ⟨pn,cd_self w hp.1⟩,
    fun hits => ret.mpr (cd_antisymm w ((op_shared_image w hi hx even xx ae hp.1 xp hn).mp hits).2 pn),
    fun hit => (op_shared_image w hi hx even xx ae hp.1 xp hn).mpr
      ⟨cd_self w hn,cd_move w (cd_self w hn) am_refl (ret.mp hit)⟩⟩

#print axioms op_first_center
#print axioms op_first_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
