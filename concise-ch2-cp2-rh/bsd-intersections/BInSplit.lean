import BInPass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f m n p x y z : X}

/-- At a fresh prime the proper divisors of p m give the full
    scan at m and the proper scan at m with each input scaled by p. -/
theorem bin_split (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (pm : ¬ CountDvd Q e o p m)
    (pn : am_mul Q e o p m n) (full : BODiv Q e o G m x)
    (line : BInPass Q e o (fun b v => ∃ t, am_mul Q e o p b t ∧ G t v) m y)
    (last : BInPass Q e o G n z) : IntrinsicSum Q x y z := by
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have hn := count_mul w hp.1 hm pn
  have nn := aq_live w pn hp.2.1 nm
  have col := bb_pass_data w data hp.1 hp.2.1
  obtain ⟨a,na⟩ := data.1 n hn nn
  obtain ⟨u,mu⟩ := (bo_repeat_data w col).1 m hm nm
  obtain ⟨v,nv⟩ := (bo_repeat_data w data).1 n hn nn
  have ay := bin_add w col hm nm ⟨n,pn,na⟩ line mu
  have az := bin_add w data hn nn na last nv
  have rp := cd_axis w hp.1
  have xu := bb_pass w data hp (rpow_zero rp) (am_one_right w rp)
    hm pm am_one_left pn full nv mu
  exact az_difference w (an_swap w xu) az ay

#print axioms bin_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
