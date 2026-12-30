import BRTest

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

def BRMember (Q : X → X → Prop) (e o i p n q j d k V h F A J : X) : Prop :=
  BRLaw Q e o i p n q j d k V h F A J ∧
  ((∃ Y, BHOne Q e o d Y k V) ↔ BFBy Q e o n d) ∧
  ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
    Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
    ((∃ r, BRRead Q e o n q j h C s a b r) ↔
      BSDOrderOne Q o C s ∧ ∃ Y, BHOne Q e o d Y k V)

theorem br_member (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (prime : CountPrime Q e o n)
    (old : hs_cube Q e o n c) (Wn : IntrinsicSum Q W n o)
    (first : BJPoint Q e o c e q) (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (reach : ∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x))
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o) (cube : hs_cube Q e o d k)
    (Vd : IntrinsicSum Q V d o) (hn : am_mul Q e o h n d)
    (dd : IntrinsicSum Q d d F) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) :
    BRMember Q e o i p n q j d k V h F A J := by
  have law := br_law w kc lc hi hp pn two en nn prime old Wn first loop gen reach hd nd cube Vd hn dd qd Ad
  have nh := aq_comm w hn (cd_axis w prime.1)
  refine ⟨law,⟨?_,?_⟩,fun _ seq _ _ _ => br_test w hd nd two dd law seq⟩
  · rintro ⟨Y,one⟩
    exact ⟨h,law.1.mp ⟨Y,one.2.1⟩,nh⟩
  rintro ⟨z,⟨r,hr,rr⟩,nz⟩
  have zh := (am_cancel w prime.2.1 nz nh).mpr am_refl
  obtain ⟨Y,pt⟩ := law.1.mpr ⟨r,hr,am_move w rr am_refl am_refl zh⟩
  exact ⟨Y,(law.2.2 Y).1.mp pt⟩

/-- All parameters of the test exist even before asking for a
    rational ordinate. In particular the negative case is meaningful. -/
theorem br_parameters (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (hd : ZRational Q e o d) :
    ∃ k V h F A J, hs_cube Q e o d k ∧ IntrinsicSum Q V d o ∧ am_mul Q e o h n d ∧
      IntrinsicSum Q d d F ∧ am_mul Q e o q d A ∧ am_mul Q e o A d J := by
  have grp := an_group w
  obtain ⟨k,cube,_⟩ := denominator_cube w (zr_axis w hd)
  obtain ⟨V,dV⟩ := grp.reversible.onto d o
  obtain ⟨h,nh⟩ := by_div w (cd_axis w prime.1) prime.2.1 d
  have rh := bp_div w (zr_whole w (.inl prime.1)) hd prime.2.1 nh
  obtain ⟨F,dd⟩ := grp.reversible.toProbeSum.total d d
  obtain ⟨A,qd,_⟩ := am_total w (an_sum_axis w am_unit (cd_axis w prime.1) en) d
  obtain ⟨J,Ad,_⟩ := am_total w (am_closed w qd (zr_axis w hd)) d
  exact ⟨k,V,h,F,A,J,cube,an_swap w dV,aq_comm w nh (zr_axis w rh),dd,qd,Ad⟩

#print axioms BRMember
#print axioms br_member
#print axioms br_parameters
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
