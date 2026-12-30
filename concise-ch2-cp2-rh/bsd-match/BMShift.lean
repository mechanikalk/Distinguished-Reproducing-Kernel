import BJChange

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Leave the reference displacement s free. The same correction
    h converts every change at every live shift to its point trace. -/
theorem bm_shift (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rs : Aligned Q e s) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (qh : IntrinsicSum Q q s h) (change : BJChange Q e o C s d x A) :
    ∃ T, IntrinsicSum Q A h T ∧ BPTrace Q e o K L i p x T := by
  have grp := an_group w
  obtain ⟨u,ud⟩ := ap_divide w rd (norm_pair_axis w pn).1 nd
  have du := aq_comm w ud rd
  obtain ⟨b,add⟩ := grp.reversible.toProbeSum.total d u
  obtain ⟨a,z,v,B,ea,aa,left,right,step⟩ := change
  have rz := am_closed w aa (ad_axis w aa)
  obtain ⟨T,qz⟩ := grp.reversible.toProbeSum.total q z
  have hb := ((bj_scale w hi seq pn rs rd nd
    (bsd_prime_trial w hi hp pn en rs qh seq) du add).2 B).mp right
  have tv := ((bj_scale w hi seq pn rz rd nd
    (bsd_prime_trial w hi hp pn en rz qz seq) du add).2 v).mp left
  exact ⟨T,an_swap w (az_difference w (an_swap w hb) (an_swap w tv) step),
    a,ea,(hj_trace w kc lc hi hp pn aa en).mpr qz⟩

theorem bm_zero (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rs : Aligned Q e s) : BSDOrderOne Q o C s ↔ IntrinsicSum Q q s o := by
  constructor
  · rintro ⟨_,val,_⟩
    obtain ⟨_,qh⟩ := (an_group w).reversible.toProbeSum.total q s
    have trial := bsd_prime_trial w hi hp pn en rs qh seq
    exact (ag_rows w am_refl am_refl ((hv_unique w seq val).mp trial).1).mp qh
  exact fun qs => ⟨e,bsd_prime_trial w hi hp pn en rs qs seq,am_one_live w⟩

#print axioms bm_shift
#print axioms bm_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
