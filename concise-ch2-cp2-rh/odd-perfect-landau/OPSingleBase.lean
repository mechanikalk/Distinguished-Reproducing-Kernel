import OPReduced

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The common positive gap and total force every prime divisor of a
    to agree with p. Removing its full power therefore leaves the unit. -/
theorem op_single_base (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hp : CountPrime Q e o p) (pa : CountDvd Q e o p a)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (all : ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
      (¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x ∧ IntrinsicSum Q x v z) :
    ∃ k, rpow_at Q e o p k a := by
  obtain ⟨x,pg,xv⟩ := (all p hp pa).2
  have only : ∀ q, CountPrime Q e o q → CountDvd Q e o q a → SameRow Q q p := by
    intro q hq qa
    obtain ⟨y,qg,yv⟩ := (all q hq qa).2
    have yx := (an_group w).cancel (an_swap w yv) (an_swap w xv) am_refl
    exact (am_cancel w ng (aq_comm w qg (cd_axis w hg)) (aq_comm w pg (cd_axis w hg))).mpr yx
  obtain ⟨k,d,m,_,pow,hm,nm,dm,free⟩ := op_strip w hp ha na
  have me : SameRow Q m e := by
    apply (hs_row_cases w m e).resolve_right
    intro ne
    obtain ⟨q,hq,qm⟩ := count_prime_factor w hm nm ne
    have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
    have ma : CountDvd Q e o m a := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
    exact free (cd_move w qm (only q hq (cd_trans w qm ma)) am_refl)
  have ad := am_congr w dm (am_one_right w (ad_axis w dm)) am_refl me
  exact ⟨k,rpow_move w pow am_refl am_refl (am_rev ad)⟩

#print axioms op_single_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
