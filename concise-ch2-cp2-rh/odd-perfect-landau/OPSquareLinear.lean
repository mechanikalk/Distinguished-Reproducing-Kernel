import OPWeightBound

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

/-- When r divides g, the correction to 1 + gk in the power
    (1+g)^k contains two copies of r. -/
theorem op_square_linear (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (pow : rpow_at Q e o x k y) (gk : am_mul Q e o g k b) (eb : IntrinsicSum Q e b c) :
    CongruentCount Q e o p y c := by
  obtain ⟨u,h,s,a,_,_,_,hu,gu,kh,gs,ea,_⟩ := op_return_triangle w hr hg rg eg pow
  have hh := count_mul w hg hu gu
  have rh := cd_trans w rg (show CountDvd Q e o g h from ⟨u,hu,gu⟩)
  obtain ⟨t,_,gh⟩ := cd_mul w hg hh
  obtain ⟨v,hv,pv⟩ := op_pair_dvd w hr.1 hh rg rh rr gh
  have ct := bezout_translate w (ag_distrib w kh gk gh gs) eb ea
  have hc := count_add w (count_one w) (count_mul w hg (rpow_count pow) gk) eb
  exact residue_symm (residue_add_multiple w hc (count_mul w hr.1 hr.1 rr)
    (aq_live w rr hr.2.1 hr.2.1) hv pv ct)

/-- Cancelling the shared factor r in a comparison modulo r²
    leaves the two coefficients congruent modulo r. -/
theorem op_square_cancel (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (rx : am_mul Q e o r x a) (ry : am_mul Q e o r y b)
    (ab : CongruentCount Q e o p a b) : CongruentCount Q e o r x y := by
  have hp := count_mul w hr.1 hr.1 rr
  rcases rc_distance w hx hy with ⟨k,hk,xk|yk⟩
  · obtain ⟨t,ht,rk⟩ := cd_mul w hr.1 hk
    have pt := residue_gap_dvd w hp ht (ag_distrib w xk rx rk ry) ab
    obtain ⟨u,hu,ru⟩ := op_unscale w hr.2.1 hr.1 rr rk pt
    exact residue_add_multiple w hx hr.1 hr.2.1 hu ru xk
  obtain ⟨t,ht,rk⟩ := cd_mul w hr.1 hk
  have pt := residue_gap_dvd w hp ht (ag_distrib w yk ry rk rx) (residue_symm ab)
  obtain ⟨u,hu,ru⟩ := op_unscale w hr.2.1 hr.1 rr rk pt
  exact residue_symm (residue_add_multiple w hy hr.1 hr.2.1 hu ru yk)

#print axioms op_square_linear
#print axioms op_square_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
