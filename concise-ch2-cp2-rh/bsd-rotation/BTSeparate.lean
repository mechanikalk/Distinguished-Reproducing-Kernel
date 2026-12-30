import BTSample
import BTBy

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

/-- An index where changing the parameter changes the response.
    For the first cubic only use indices where three passes. -/
def BTChange (Q : X → X → Prop) (e o n q d g : X) : Prop :=
  ∃ p, BTSample Q e o n q d p ∧ BTMark Q e o q p q ∧ ¬ BTShift Q e o q p d g

def BTDifferent (Q : X → X → Prop) (e o n q d g k : X) : Prop :=
  ∃ p, BTSample Q e o n q d p ∧ BTMark Q e o q p q ∧
    ¬ (BTShift Q e o q p d g ↔ BTShift Q e o q p d k)

theorem bt_stable (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (hg : rc_count Q e o g)
    (free : ∀ p, BTSample Q e o n q d p → ¬ CountDvd Q e o p g)
    (base : BNBase Q e o q g) :
    ¬ BTChange Q e o n q d g := by
  rintro ⟨p,⟨hp,pn,pq,pd,h,spin⟩,mark,fail⟩
  have three := count_prime_three w two (an_swap w en)
  have pg := free p ⟨hp,pn,pq,pd,h,spin⟩
  apply fail
  apply (bt_shift w hi prime two en nn hp pn pq spin hd pd hg pg).mpr
  rcases base with sq|⟨b,qg,sq⟩
  · exact bt_pass w hi prime two en nn hp pn pq spin hg pg sq
  have miss : ¬ CountDvd Q e o p q := by
    rintro ⟨l,hl,pl⟩
    have le := (three.2.2.2 p l hp.1 hl pl).resolve_left hp.2.2.1
    exact pq (am_congr w (am_one_right w (cd_axis w hp.1)) pl am_refl (am_rev le))
  have pb := fun div => (count_euclid w hp three.1 hg qg div).elim miss pg
  have pass := bt_pass w hi prime two en nn hp pn pq spin (count_mul w three.1 hg qg) pb sq
  exact ((bt_product w hi prime two en nn hp pn pq spin three.1 miss hg pg qg).mp pass).mp mark

theorem bt_different (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (hg : rc_count Q e o g) (gj : CountDvd Q e o g J)
    (hk : rc_count Q e o k) (kj : CountDvd Q e o k J) (gk : am_mul Q e o g k b) :
    BTDifferent Q e o n q d g k ↔ BTChange Q e o n q d b := by
  have test : ∀ p, BTSample Q e o n q d p →
      (BTShift Q e o q p d b ↔ (BTShift Q e o q p d g ↔ BTShift Q e o q p d k)) := by
    rintro p ⟨hp,pn,pq,pd,h,spin⟩
    have pj := bt_miss w (count_prime_three w two (an_swap w en)) hp pq hd pd qd Ad
    exact bt_pair w hi prime two en nn hp pn pq spin hd pd hg (fun hit => pj (cd_trans w hit gj))
      hk (fun hit => pj (cd_trans w hit kj)) gk
  constructor
  · rintro ⟨p,sp,mark,ne⟩
    exact ⟨p,sp,mark,fun same => ne ((test p sp).mp same)⟩
  rintro ⟨p,sp,mark,ne⟩
  exact ⟨p,sp,mark,fun same => ne ((test p sp).mpr same)⟩

#print axioms BTChange
#print axioms BTDifferent
#print axioms bt_stable
#print axioms bt_different
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
