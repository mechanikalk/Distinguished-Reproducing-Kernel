import OPGridExists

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

/-- Two readings together account for a power of p in one count.
    The sum of the exponents is taken before the divisibility test. -/
def OPGridPower (Q : X → X → Prop) (e o p a b s : X) : Prop :=
  ∃ i x, IntrinsicSum Q a b i ∧ rpow_at Q e o p i x ∧ CountDvd Q e o x s

theorem op_grid_power_mul (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (first : OPGridPower Q e o p a b x) (second : OPGridPower Q e o p c d y)
    (ac : IntrinsicSum Q a c g) (bd : IntrinsicSum Q b d h)
    (xy : am_mul Q e o x y z) : OPGridPower Q e o p g h z := by
  obtain ⟨i,r,ab,pr,rx⟩ := first
  obtain ⟨j,s,cd,ps,sy⟩ := second
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have hs := op_period_power_count w hp ps
  obtain ⟨l,_,rs⟩ := cd_mul w (op_period_power_count w hp pr) hs
  obtain ⟨t,ht,st⟩ := id sy
  exact ⟨k,l,op_grid_add w ab cd ij ac bd,rpow_add w pr ps ij rs,
    op_pair_dvd w hs (count_mul w hs ht st) rx sy rs xy⟩

theorem op_grid_power_zero (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hs : rc_count Q e o s) (ao : SameRow Q a o) (bo : SameRow Q b o) :
    OPGridPower Q e o p a b s :=
  ⟨o,e,(rc_add_zero w bo).mpr ao,rpow_zero (cd_axis w hp),s,hs,am_one_left⟩

theorem op_grid_power_end (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (total : OPGridPower Q e o p a b s) (ax : Within Q e o x a) (by' : Within Q e o y b)
    (xy : IntrinsicSum Q x y i) (pi : rpow_at Q e o p i u) : CountDvd Q e o u s := by
  obtain ⟨j,v,ab,pj,vs⟩ := total
  obtain ⟨k,hk,ik⟩ := op_limit_add w ax by' xy ab
  obtain ⟨z,_,pk,_⟩ := rpow_total w (cd_axis w hp) hk
  exact cd_trans w ⟨z,op_period_power_count w hp pk,(rpow_add_iff w pi pk ik).mp pj⟩ vs

#print axioms OPGridPower
#print axioms op_grid_power_mul
#print axioms op_grid_power_zero
#print axioms op_grid_power_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
