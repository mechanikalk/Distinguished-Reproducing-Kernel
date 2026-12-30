import OPOrbitScale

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

/-- Add on the two rows, then on the two columns. -/
theorem op_grid_add (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b h) (cd : IntrinsicSum Q c d i)
    (hi : IntrinsicSum Q h i j) (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l) :
    IntrinsicSum Q k l j := by
  obtain ⟨m,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  have am := az_rotate w ab bi hi
  have cl := az_rotate w cd (an_swap w bd) (an_swap w bi)
  exact an_swap w (az_rotate w (an_swap w cl) (an_swap w ac) (an_swap w am))

/-- The two ways of reaching the same count from a weight u.
    In ordinary labels, a u + b = z u + v. -/
def OPRootLine (Q : X → X → Prop) (e o a z b v u : X) : Prop :=
  rc_count Q e o u ∧ ∃ c d h, am_mul Q e o a u c ∧ am_mul Q e o z u d ∧
    IntrinsicSum Q c b h ∧ IntrinsicSum Q d v h

/-- If the offsets agree modulo a prime, a nonzero weight
    forces agreement of the two multipliers. -/
theorem op_root_line (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a) (hz : rc_count Q e o z)
    (line : OPRootLine Q e o a z b v u) (bv : CongruentCount Q e o r b v)
    (diff : ¬ CongruentCount Q e o r a z) : CountDvd Q e o r u := by
  obtain ⟨hu,c,d,h,au,zu,cb,dv⟩ := line
  have hc := count_mul w ha hu au
  have hd := count_mul w hz hu zu
  obtain ⟨t,cv⟩ := (an_group w).reversible.toProbeSum.total c v
  have th := residue_add_right w hr.1 hr.2.1 (residue_symm bv) hc (an_swap w cv) (an_swap w cb)
  have cd := op_residue_remove w hr.1 hr.2.1 hc hd cv dv th
  refine (cd_decide w hr.1 hu).resolve_right ?_
  intro ru
  exact diff (op_residue_cancel w hr hu ru ha hz (aq_comm w au (cd_axis w hu))
    (aq_comm w zu (cd_axis w hu)) cd)

#print axioms op_grid_add
#print axioms OPRootLine
#print axioms op_root_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
