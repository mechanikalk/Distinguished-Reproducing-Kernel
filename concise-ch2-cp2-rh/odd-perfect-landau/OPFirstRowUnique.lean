import OPFirstRow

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

/-- The first mark is unique, even when the two tests use
    different turns and different motion representatives. -/
theorem op_first_row_unique (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hj : Turn Q e o j) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (even : CountEven Q e o x) (left : OPFirstRow Q e o i x p)
    (right : OPFirstRow Q e o j x q) : SameRow Q p q := by
  obtain ⟨k,hk,kk⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨k,hk,(ri_double w two).mpr kk⟩
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨hp,xp,r,hr,pr⟩ := (op_first_row_test w hi two hx dx xx ae).mp left
  obtain ⟨hq,xq,qn⟩ := (op_first_row_test w hj two hx dx xx ae).mp right
  exact am_rev ((op_large w hx nx xx ae hp xp hr pr).2.2.1 q hq xq qn)

#print axioms op_first_row_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
