import OPRaiseSplit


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


/-- At either of the permitted lengths the correction is an even
    count below r. The same correction reads as the odd length. -/
theorem op_raise_case {F E J H B N L T U V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hf : CountPrime Q e o F) (he : CountPrime Q e o E) (le : IntrinsicSum Q J e E)
    (dl : Within Q e o d J) (oe : ¬ CountDvd Q e o d E) (ef : Within Q e o E F)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o F x m) (nm : ¬ SameRow Q m o)
    (odd : ¬ CountDvd Q e o d m)
    (hq : CountPrime Q e o q) (qf : ¬ SameRow Q q F)
    (full : rpow_at Q e o q J y) (yv : am_mul Q e o y v m) (scan : DivisorRead Q e o y i z)
    (rh : rpow_at Q e o r H B) (fb : am_mul Q e o F B z) (rz : CountDvd Q e o r z)
    (hy' : rc_count Q e o N) (yy : am_mul Q e o N N v)
    (read : DivisorRead Q e o v c s) (sa : CountDvd Q e o s a)
    (ff : am_mul Q e o F F U) (uf : am_mul Q e o U F V) (vv : IntrinsicSum Q V V L)
    (hL : rc_count Q e o L) (fl : Within Q e o F L) (lt : rpow_at Q e o L F T)
    (tr : Smaller Q e o T r) (fr : Smaller Q e o F r) : False := by
  have er := op_limit_strict w he.1 hr.1 ef fr
  have re : ¬ SameRow Q r E := fun eq => read_no_back w er
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  have rt : ¬ SameRow Q r F := fun eq => read_no_back w fr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  have jf := within_trans w ⟨e,count_one w,le⟩ ef
  have lq := op_raise_high w hf hr hq hL fl lt tr jf full scan rz
  obtain ⟨prod,H',V',U',Z',hh,step,mul,ju,uu,eq⟩ :=
    op_hept_return w two three hf he le dl oe re hr rd pow first hp bp hx xx pe tx nm odd rt
      hq qf (within_trans w fl lq) full yv scan rh fb rz hy' yy read sa
  exact op_raise_miss w two hf hr hq ff uf vv lq le dl ef oe er full scan prod hh step mul ju uu eq

#print axioms op_raise_case
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
