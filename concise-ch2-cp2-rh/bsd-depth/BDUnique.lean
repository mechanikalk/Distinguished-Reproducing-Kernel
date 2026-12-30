import BDExpansion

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

/-- Compare two proposed expansions at one live displacement.
    Use the same actual measurement for both proposals. -/
theorem bd_sample (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rx : Aligned Q e x) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (one : BDExpansion Q e o C x m j) (other : BDExpansion Q e o C x Y J) :
    ∃ a b r, am_mul Q e o j d a ∧ am_mul Q e o J d b ∧
      IntrinsicSum Q m a r ∧ IntrinsicSum Q Y b r := by
  obtain ⟨s,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  obtain ⟨t,u,z,read⟩ := bd_read w (an_sum_axis w rx rd xd)
  obtain ⟨T,qz⟩ := (an_group w).reversible.toProbeSum.total q z
  have val := bsd_prime_trial w hi hp pn en (bd_axis w read).2.2.2 qz seq
  obtain ⟨a,r,ja,mr,dr⟩ := (one s t u z d read xd T).mp val
  obtain ⟨b,l,jb,ml,dl⟩ := (other s t u z d read xd T).mp val
  exact ⟨a,b,r,ja,jb,mr,(ag_rows w am_refl am_refl ((am_cancel w nd dl dr).mpr am_refl)).mp ml⟩

/-- Displacements one and two recover both coefficients. -/
theorem bd_unique (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (rx : Aligned Q e x)
    (one : BDExpansion Q e o C x m j) (other : BDExpansion Q e o C x Y J) :
    SameRow Q Y m ∧ SameRow Q J j := by
  have grp := an_group w
  obtain ⟨_,_,_,a,b,r,s⟩ := bd_sample w hi hp pn seq en rx am_unit (am_one_live w) one other
  obtain ⟨_,_,_,A,B,R,S⟩ := bd_sample w hi hp pn seq en rx
    (an_sum_axis w am_unit am_unit two) (ri_two_live w two) one other
  have x2 := ag_distrib w two a a A
  have y2 := ag_distrib w two b b B
  have eq := grp.cancel (defect_assoc w s y2 S) (defect_assoc w r x2 R) am_refl
  have jj := am_trans (am_rev (am_congr w b (am_one_right w (ad_axis w b)) am_refl am_refl))
    (am_trans eq (am_congr w a (am_one_right w (ad_axis w a)) am_refl am_refl))
  exact ⟨grp.cancel (an_swap w ((ag_rows w am_refl eq am_refl).mp s)) (an_swap w r) am_refl,jj⟩

#print axioms bd_sample
#print axioms bd_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
