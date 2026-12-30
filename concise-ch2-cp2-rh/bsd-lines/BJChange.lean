import BJMirror
import BPReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B E F G H R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Look at the change of normalized area from the displacement of
    x to the common split. Use the same shift and columns twice. -/
def BJChange (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s r x t : X) : Prop :=
  ∃ a z d b, IntrinsicSum Q e a x ∧ am_mul Q e o a a z ∧
    BJScale Q e o C z r d ∧ BJScale Q e o C s r b ∧ IntrinsicSum Q d t b

/-- Subtraction eliminates the common multiplier sum. This works
    at every live shift, including the norm and the unit. -/
theorem bj_change (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (qs : IntrinsicSum Q q s o) (rr : Aligned Q e r) (nr : ¬ SameRow Q r o)
    (rx : Aligned Q e x) :
    BJChange Q e o C s r x t ↔ BPTrace Q e o K L i p x t := by
  have grp := an_group w
  have rn := (norm_pair_axis w pn).1
  obtain ⟨u,ur⟩ := ap_divide w rr rn nr
  have prod := aq_comm w ur rr
  obtain ⟨b,ru⟩ := grp.reversible.toProbeSum.total r u
  have rs := az_diff_axis w (an_sum_axis w am_unit rn en) (am_null w) qs
  have split := (bj_scale w hi seq pn rs rr nr (bsd_prime_trial w hi hp pn en rs qs seq)
    prod ru).2
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · rintro ⟨a,z,d,B,ea,aa,one,two,dt⟩
    have rz := am_closed w aa (ad_axis w aa)
    obtain ⟨c,qz⟩ := grp.reversible.toProbeSum.total q z
    have cd := (bj_scale w hi seq pn rz rr nr (bsd_prime_trial w hi hp pn en rz qz seq)
      prod ru).2 d
    have eq := grp.cancel ((split B).mp two) (zero b).1 am_refl
    have ct := grp.cancel (an_swap w (cd.mp one)) dt (am_rev eq)
    exact ⟨a,ea,(hj_trace w kc lc hi hp pn aa en).mpr ((ag_rows w am_refl am_refl ct).mp qz)⟩
  rintro ⟨a,ea,read⟩
  have ra := az_diff_axis w am_unit rx ea
  obtain ⟨z,aa,_⟩ := am_total w ra a
  have rz := am_closed w aa ra
  have qt := (hj_trace w kc lc hi hp pn aa en).mp read
  obtain ⟨d,td⟩ := grp.reversible.onto t b
  have get := (bj_scale w hi seq pn rz rr nr (bsd_prime_trial w hi hp pn en rz qt seq)
    prod ru).2 d
  exact ⟨a,z,d,b,ea,aa,get.mpr td,(split b).mpr (zero b).1,an_swap w td⟩

#print axioms BJChange
#print axioms bj_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
