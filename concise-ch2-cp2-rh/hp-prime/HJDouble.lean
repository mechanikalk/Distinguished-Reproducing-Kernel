import HJWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b d i m n p q z : X}
variable {K L : X → X → X → Prop}

/-- At the one-step root, the first columns are (−1,z) and (1,1).
    Reading these very columns again in the same frame gives (−n,0)
    and (0,−n). This calculation needs only the multiplier's norm. -/
theorem hj_double_read (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (en : IntrinsicSum Q e n q) (root : IntrinsicSum Q q z o)
    (fr : PlaneFrame Q e o e e b) :
    ∃ a u, IntrinsicSum Q e a o ∧ IntrinsicSum Q n u o ∧
      (PrimeProbe Q e o K L b d p e o a ∧ PrimeProbe Q e o K L b d o e o z) ∧
      (PrimeProbe Q e o K L b d p o e e ∧ PrimeProbe Q e o K L b d o o e e) ∧
      (PrimeProbe Q e o K L b d p a z u ∧ PrimeProbe Q e o K L b d o a z o) ∧
      (PrimeProbe Q e o K L b d p e e o ∧ PrimeProbe Q e o K L b d o e e u) := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,ea,ii⟩ := hi
  obtain ⟨u,nu,_⟩ := grp.inverse n
  obtain ⟨v,zv,_⟩ := grp.inverse z
  have rn := (norm_pair_axis w pn).1
  have rz := am_closed w dd (ad_axis w dd)
  have ra := am_closed w ii (ad_axis w ii)
  have nz := an_swap w (az_difference w root ea en)
  have ez := an_swap w (az_difference w root nu (an_swap w en))
  have za := aq_comm w (sign_mul w ea zv) rz
  have na := aq_comm w (sign_mul w ea nu) rn
  refine ⟨a,u,ea,nu,?_,?_,?_,?_⟩
  · exact (probe_step_iff w k' l' fr fr dd pn am_unit (am_null w)).mpr
      ⟨z,n,am_one_right w rz,(zero z).1,am_one_right w rn,nz⟩
  · exact (probe_step_iff w k' l' fr fr dd pn (am_null w) am_unit).mpr (second_start w rz rn)
  · exact (probe_step_iff w k' l' fr fr dd pn ra rz).mpr ⟨v,u,za,zv,na,(zero u).2⟩
  · exact (probe_step_iff w k' l' fr fr dd pn am_unit am_unit).mpr
      ⟨z,n,am_one_right w rz,ez,am_one_right w rn,nu⟩

/-- Along the actual prime walk the first trace is zero. The repeated
    step has trace −2n, which is live since the prime is live. -/
theorem hj_double (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (dd : am_mul Q e o d d z) (en : IntrinsicSum Q e n q) (root : IntrinsicSum Q q z o)
    (product : am_mul Q e o p p m) (fr : PlaneFrame Q e o e e b) :
    ∃ a u t, IntrinsicSum Q e a o ∧ IntrinsicSum Q n u o ∧ IntrinsicSum Q u u t ∧
      ProbeWalk Q e o K L i d p a z e e ∧ ProbeTrace Q e o K L i d p o ∧
      ProbeWalk Q e o K L i d m u o o u ∧ ProbeTrace Q e o K L i d m t ∧ ¬ SameRow Q t o := by
  obtain ⟨a,u,ea,nu,left,right,left',right'⟩ := hj_double_read w k' l' hi pn dd en root fr
  have start : ProbeWalk Q e o K L i d e e o o e := fun _ base _ => base
  have first := probe_walk_step start hp (am_one_right w (ad_axis w product)) fr left right
  have second := probe_walk_step first hp product fr left' right'
  obtain ⟨t,uu⟩ := (an_group w).reversible.toProbeSum.total u u
  refine ⟨a,u,t,ea,nu,uu,first,⟨a,z,e,e,first,an_swap w ea⟩,second,⟨u,o,o,u,second,uu⟩,?_⟩
  intro blank
  have uo := ri_half_unique w uu ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 blank
  exact hp.2.1 ((norm_zero w pn).mp ((rc_add_zero w uo).mp nu))

#print axioms hj_double_read
#print axioms hj_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
