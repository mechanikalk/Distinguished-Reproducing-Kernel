import OPOrbitCompare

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


/-- Reducing the exponent at any known return preserves the
    residue of the power. The exponent need not be minimal. -/
theorem op_orbit_reduce (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hr : rc_count Q e o r)
    (rx : rpow_at Q e o r x y) (ye : CongruentCount Q e o q y e)
    (ra : rpow_at Q e o r a b) (ri : rpow_at Q e o r i j)
    (ai : CongruentCount Q e o x a i) : CongruentCount Q e o q b j := by
  obtain ⟨u,v,g,⟨hu,hg,_,m,xu,mg⟩,⟨hv,_,_,n,xv,ng⟩⟩ := ai
  obtain ⟨l,_,rg,_⟩ := rpow_total w (cd_axis w hr) hg
  have hl := op_period_power_count w hr rg
  have reduce : ∀ t p z s, rc_count Q e o t → am_mul Q e o x t p →
      IntrinsicSum Q p g z → rpow_at Q e o r z s → CongruentCount Q e o q s l := by
    intro t p z s ht xt pg rz
    obtain ⟨k,_,rp,_⟩ := rpow_total w (cd_axis w hr) (count_mul w (rpow_count rx) ht xt)
    have ke := op_multiple_return w hr hq.1 hq.2.1 rx rp ⟨t,ht,xt⟩ ye
    exact residue_mul_right w hq.1 hq.2.1 ke hl ((rpow_add_iff w rp rg pg).mp rz) am_one_left
  exact residue_trans w hq.1 (reduce u m a b hu xu mg ra)
    (residue_symm (reduce v n i j hv xv ng ri))

/-- A fixed congruence gives a comparison at every matching exponent. -/
theorem op_orbit_raise (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hs : rc_count Q e o s)
    (rs : CongruentCount Q e o q r s)
    (ri : rpow_at Q e o r i a) (si : rpow_at Q e o s i b) : CongruentCount Q e o q a b := by
  refine rpow_induct ri (fun i a => ∀ b, rpow_at Q e o s i b →
    CongruentCount Q e o q a b) ?_ ?_ b si
  · intro i a io ae b sb
    have be := (rpow_zero_iff w (cd_axis w hs) io).mp sb
    exact residue_of_row w hq.1 hq.2.1 (count_move w (count_one w) (am_rev ae))
      (am_trans ae (am_rev be))
  intro i j a c ri ih ij ra b sj
  obtain ⟨z,_,sz,_⟩ := rpow_total w (cd_axis w hs) (rpow_count ri)
  exact residue_mul w hq.1 hq.2.1 rs (ih z sz) ra ((rpow_step w sz ij).mp sj)

#print axioms op_orbit_reduce
#print axioms op_orbit_raise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
