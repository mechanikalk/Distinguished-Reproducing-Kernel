import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n k l x u : X}

/-- Testing x at nk amounts to testing kx at n. A missed pole
    therefore leaves kx with a clearing row prime to n. -/
theorem bin_layer_clear (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hk : Whole Q e o k)
    (nk : am_mul Q e o n k l) (rx : ZRational Q e o x)
    (miss : ¬ BPoAt Q e o n l x) (kx : am_mul Q e o k x u) :
    BPoClear Q e o n u := by
  rcases bpo_either w prime (zr_mul w (zr_whole w hk) rx kx) with ⟨v,b,a,nu,rest⟩|clear
  · exact (miss ⟨v,b,a,am_compose w nk kx nu,rest⟩).elim
  exact clear

/-- Absorb one factor of n into the clearing row. The same signed
    numerator witnesses a pole one layer earlier. -/
theorem bin_layer_sub (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hk : Whole Q e o k)
    (nk : am_mul Q e o n k l) (hit : BPoAt Q e o n l x) :
    BPoAt Q e o n k x := by
  obtain ⟨v,b,a,lx,hb,bv,ha,oa⟩ := hit
  obtain ⟨u,kx,_⟩ := am_total w (am_star_axis w (whole_real w hk)) x
  obtain ⟨d,bn,_⟩ := am_total w (ad_axis w bv) n
  exact ⟨u,d,a,kx,whole_mul w hb (.inl prime.1) bn,
    am_compose w bn (bhc_assoc w nk kx lx) bv,ha,oa⟩

#print axioms bin_layer_clear
#print axioms bin_layer_sub
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
