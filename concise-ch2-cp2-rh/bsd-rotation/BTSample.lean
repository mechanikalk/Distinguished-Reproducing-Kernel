import BTSupply
import BTShift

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

/-- A rotation at a prime retained by this member. -/
def BTSample (Q : X → X → Prop) (e o n q d p : X) : Prop :=
  CountPrime Q e o p ∧ ¬ SameRow Q p n ∧ ¬ SameRow Q p q ∧
    ¬ CountDvd Q e o p d ∧ ∃ h, BTSpin Q e o p h

/-- For h = 3t² the nontrivial cube root h is itself a square,
    namely the square of h². So the third count passes as well. -/
theorem bt_sample (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ p, BTSample Q e o n q d p ∧ BTMark Q e o q p q := by
  have three := count_prime_three w two (an_swap w en)
  obtain ⟨t,ht,nt⟩ := cd_mul w prime.1 hd
  have live := aq_live w nt prime.2.1 nd
  obtain ⟨u,hu,dt⟩ := cd_mul w hd ht
  obtain ⟨p,h,hp,pn,pq,pu,⟨l,nq,lu⟩,spin⟩ :=
    bt_supply w two en hu (aq_live w dt nd live)
  have pd := fun div => pu (cd_trans w div ⟨t,ht,dt⟩)
  have pt := fun div => pu (cd_trans w div ⟨d,hd,aq_comm w dt (cd_axis w ht)⟩)
  have miss : ¬ CountDvd Q e o p q := by
    rintro ⟨k,hk,pk⟩
    have ke := (three.2.2.2 p k hp.1 hk pk).resolve_left hp.2.2.1
    exact pq (am_congr w (am_one_right w (cd_axis w hp.1)) pk am_refl (am_rev ke))
  refine ⟨p,⟨hp,pn,pq,pd,h,spin⟩,(bt_mark w hi prime two en nn hp pn pq spin three.1 miss).mpr ?_⟩
  obtain ⟨b,hb,tt⟩ := cd_mul w ht ht
  have qb := bhc_assoc w (aq_comm w nq (cd_axis w three.1)) (bhc_assoc w nt dt tt) lu
  have pb := fun div => pt ((bhc_square w hp ht tt).mp div)
  have root : BTRoot Q e o p b := ⟨t,b,ht,tt,residue_refl w hb hp.1 hp.2.1⟩
  apply (bt_multiply w hp hb pb three.1 root (aq_comm w qb (cd_axis w hb))).mpr
  obtain ⟨hh,_,k,⟨a,h2,h3⟩,ke⟩ := spin
  have ha := count_mul w hh hh h2
  obtain ⟨v,_,aa⟩ := cd_mul w ha ha
  have kh := am_compose w (aq_comm w h3 (cd_axis w ha)) h2 aa
  exact ⟨a,v,ha,aa,residue_mul_right w hp.1 hp.2.1 ke hh kh am_one_left⟩

#print axioms BTSample
#print axioms bt_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
