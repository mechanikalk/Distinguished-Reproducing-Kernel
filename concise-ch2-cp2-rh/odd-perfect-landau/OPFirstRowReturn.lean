import OPFirstRowFar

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

/-- Identification. First meeting a new immediate image and
    returning its own mark must happen at the same input.
    Neither side of this equivalence is assumed. -/
theorem op_first_row_return (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∀ m, rc_count Q e o m → ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ ∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro many m hm
    obtain ⟨x,p,hx,mx,_,all⟩ := many m hm
    obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := plus a e
    obtain ⟨first,hit⟩ := all i hi
    exact ⟨x,a,n,hx,mx,xx,ae,(count_image_prime w (rc_succ ha ae) (roc_live w ha ae)).mpr
      ((op_first_row_whole w hi hx xx ae first).mp hit)⟩
  intro many m hm
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨l,me⟩ := plus m e
  obtain ⟨x,a,n,hx,lx,xx,ae,hn⟩ := many l (rc_succ hm me)
  have mx := read_smaller_back w me lx
  have dx := (cd_decide w (rc_succ (count_one w) two) hx).resolve_right
    (fun ox => read_no_back w lx ⟨m,hm,(ag_rows w
      (am_rev ((op_square_odd w two hx ox xx ae).2.mp hn)) am_refl am_refl).mp (an_swap w me)⟩)
  obtain ⟨k,hk,dk⟩ := id dx
  have xn := pairing_below w ae (count_square_bound w hx xx)
  exact ⟨x,n,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,fun _ hj =>
    ⟨(op_first_row_test w hj two hx dx xx ae).mpr ⟨hn,xn,cd_self w hn.1⟩,
      (op_column_return w hj hx xx ae n).mpr am_refl⟩⟩

#print axioms op_first_row_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
