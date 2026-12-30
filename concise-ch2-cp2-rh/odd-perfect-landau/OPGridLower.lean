import OPGridEnergy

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

variable {H : X → X → Prop}

/-- If h+1 visits at each label give at most n visits,
    the number of ordered collisions is at least hn. -/
theorem op_grid_lower (w : rw_marked Q e o f M D P)
    (read : OPGridBins Q e o H b n s)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e c)
    (bc : am_mul Q e o b c y) (yn : Within Q e o y n)
    (hn : am_mul Q e o h n x) : Within Q e o x s := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := rc_succ hh he
  obtain ⟨hb,hN,_⟩ := op_grid_counts w read
  obtain ⟨d,hd,cc⟩ := cd_mul w hc hc
  obtain ⟨a,_,cn⟩ := cd_mul w hc hN
  obtain ⟨u,_,db⟩ := cd_mul w hd hb
  obtain ⟨g,tw⟩ := plus a a
  obtain ⟨t,ns⟩ := plus n s
  obtain ⟨v,tu⟩ := plus t u
  have cy := op_reassociate w cc (aq_comm w bc (cd_axis w hc)) db
  have ua := op_within_mul w hc yn cy cn
  have gv := op_grid_energy w read hc cc cn tw ns db tu
  obtain ⟨l,ta⟩ := plus t a
  have gl := within_trans w gv ((op_shift w tu ta).mpr ua)
  have at' := (op_shift w tw (an_swap w ta)).mp gl
  exact (op_shift w (an_swap w (ad_right w (an_group w) he hn am_one_left cn)) ns).mp at'

#print axioms op_grid_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
