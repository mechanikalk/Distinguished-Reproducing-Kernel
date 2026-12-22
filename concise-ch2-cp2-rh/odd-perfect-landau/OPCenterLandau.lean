import OPCenterAgreement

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

/-- Identification uses the universal existence of a center.
    No existence of an input with agreement is assumed outside
    the two directions of the equivalence. -/
theorem op_center_landau (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∀ m, rc_count Q e o m → ∃ x, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ OPCenterAgreement Q e o x) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have live : ∀ m x, rc_count Q e o m → Smaller Q e o m x → ¬ SameRow Q x o :=
    fun m _ hm mx xo => read_no_back w mx
      ⟨m,hm,(ag_rows w (am_rev xo) am_refl am_refl).mp
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).1⟩
  constructor
  · intro many m hm
    obtain ⟨x,hx,mx,even,agree⟩ := many m hm
    obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := plus a e
    have cover := (op_center_agreement w hi hx (live m x hm mx) even xx ae).mp agree
    exact ⟨x,a,n,hx,mx,xx,ae,(count_image_prime w (rc_succ ha ae) (roc_live w ha ae)).mpr cover⟩
  intro many m hm
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨l,me⟩ := plus m e
  obtain ⟨x,a,n,hx,lx,xx,ae,hn⟩ := many l (rc_succ hm me)
  have mx := read_smaller_back w me lx
  have dx := (cd_decide w (rc_succ (count_one w) two) hx).resolve_right
    (fun ox => read_no_back w lx ⟨m,hm,(ag_rows w
      (am_rev ((op_square_odd w two hx ox xx ae).2.mp hn)) am_refl am_refl).mp (an_swap w me)⟩)
  obtain ⟨k,hk,dk⟩ := id dx
  have even : CountEven Q e o x := ⟨k,hk,(ri_double w two).mp dk⟩
  exact ⟨x,hx,mx,even,(op_center_agreement w hi hx (live m x hm mx) even xx ae).mpr
    ((count_image_prime w hn.1 hn.2.1).mp hn)⟩

#print axioms op_center_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
