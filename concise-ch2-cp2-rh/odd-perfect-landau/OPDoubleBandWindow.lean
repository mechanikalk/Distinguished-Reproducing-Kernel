import OPDoubleBandLow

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

/-- Exact range of scales retaining a specified prime norm. -/
theorem op_double_band_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (dn : Within Q e o d n) (dz : am_mul Q e o d n z)
    (test : OPDoubleBand Q e o d n y) (hx : rc_count Q e o x)
    (even : CountDvd Q e o d x) (xx : am_mul Q e o x x c)
    (ce : IntrinsicSum Q c e s) (hs : CountPrime Q e o s) :
    CountDvd Q e o s y ↔ Smaller Q e o n x ∧ Within Q e o x z := by
  constructor
  · intro sy
    obtain ⟨a,m,u,v,h,nn,ae,prod,proj,_,he,gcd⟩ := test
    have hd := rc_succ (count_one w) two
    have hz := count_mul w hd hn dz
    have nx : ¬ SameRow Q x o := fun xo => hs.2.2.1
      (am_rev ((rc_add_zero w ((am_zero w xx).mpr (.inl xo))).mp (an_swap w ce)))
    have ms := op_batch_high w proj he gcd hs sy
    refine ⟨(op_double_band_order w hn nn ae hx nx xx ce).mp ms,?_⟩
    apply (op_bound w hx hz).resolve_right
    intro zx
    obtain ⟨b,_,zz⟩ := cd_mul w hz hz
    obtain ⟨l,be⟩ := (an_group w).reversible.toProbeSum.total b e
    have ls := (op_double_band_order w hz zz be hx nx xx ce).mpr zx
    exact read_no_back w ls (op_double_band_low w hd prod dz hz
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ zz be hs (cd_trans w sy gcd.2.2.1))
  exact fun range => (op_double_band_keep w two hn dn dz test hx even range.1 range.2 xx ce hs).1

#print axioms op_double_band_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
