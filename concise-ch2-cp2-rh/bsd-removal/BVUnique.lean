import BVSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p a b x : X}

/-- The unsigned gap between two representatives is null. Its square,
    hence the gap itself, is divisible by the prime. -/
theorem bv_unique (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ap : Smaller Q e o a p) (bp : Smaller Q e o b p)
    (xa : BVAt Q e o p x a) (xb : BVAt Q e o p x b) : SameRow Q a b := by
  obtain ⟨u,au,nu⟩ := xa
  obtain ⟨v,bv,nv⟩ := xb
  obtain ⟨d,hd,gap⟩ := rc_distance w ha hb
  have nd : BVNull Q e o p d := by
    rcases gap with ad|bd
    · exact bv_null_diff w hp nv nu (az_difference w bv au ad)
    exact bv_null_diff w hp nu nv (az_difference w au bv bd)
  obtain ⟨_,_,dd⟩ := cd_mul w hd hd
  obtain ⟨k,hk,pk⟩ := (bhc_square w hp hd dd).mp
    (bv_square w hp nd (.inl hd) am_one_left (count_one w) dd)
  apply residue_small_eq w hp.1 ha hb ap bp
  rcases gap with ad|bd
  · exact residue_add_multiple w ha hp.1 hp.2.1 hk pk ad
  exact residue_symm (residue_add_multiple w hb hp.1 hp.2.1 hk pk bd)

#print axioms bv_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
