import OPCapReturnSign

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

/-- Multiplication by a signed unit gives either the original
    class or a sum divisible by the modulus. -/
theorem op_cap_return_scale (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z) (xz : am_mul Q e o x z t)
    (tr : CongruentCount Q e o m t r) :
    (CongruentCount Q e o m z e → CongruentCount Q e o m x r) ∧
    ((∃ a, IntrinsicSum Q z e a ∧ CountDvd Q e o m a) →
      ∃ b, IntrinsicSum Q x r b ∧ CountDvd Q e o m b) := by
  constructor
  · intro ze
    exact residue_trans w hm
      (residue_mul_right w hm nm (residue_symm ze)
        hx am_one_left (aq_comm w xz (cd_axis w hz))) tr
  rintro ⟨a,ze,ma⟩
  have ha := rc_succ hz ze
  obtain ⟨u,_,ax⟩ := cd_mul w hx ha
  have tx := ag_distrib w ze xz (am_one_right w (cd_axis w hx)) ax
  obtain ⟨b,xr⟩ := (an_group w).reversible.toProbeSum.total x r
  have ub := residue_add_right w hm nm tr hx tx (an_swap w xr)
  exact ⟨b,xr,residue_dvd_transport w hm ub (cd_trans w ma ⟨x,hx,aq_comm w ax (cd_axis w ha)⟩)⟩

/-- A divisor of v times the reading forces the next power,
    multiplied by v, to have the same residue as v. -/
theorem op_cap_return_lock (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a i b) (pa : am_mul Q e o p a z)
    (hv : rc_count Q e o v) (vb : am_mul Q e o v b t)
    (div : CountDvd Q e o m t) (vz : am_mul Q e o v z r) :
    CongruentCount Q e o m r v := by
  obtain ⟨h,hh,he⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have hb := (count_read_counts w first.2).2.2
  obtain ⟨s,hs,hs'⟩ := cd_mul w hh hb
  obtain ⟨u,_,vs⟩ := cd_mul w hv hs
  have vu := ag_distrib w (an_swap w (op_geometric w hp pow first he pa hs'))
    (am_one_right w (cd_axis w hv)) vs vz
  have th := am_compose w vb (aq_comm w hs' (cd_axis w hb)) vs
  obtain ⟨j,hj,mj⟩ := cd_trans w div ⟨h,hh,th⟩
  exact residue_symm (residue_add_multiple w hv hm nm hj mj vu)

#print axioms op_cap_return_scale
#print axioms op_cap_return_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
