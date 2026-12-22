import OPFirstBranch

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


/-- The old mark p lies above every divisor of t, while t misses
    the old cofactor q. Thus adjoining p to q leaves the common
    part of the two actual norms equal to c. -/
theorem op_first_link (w : rw_marked Q e o f M D P)
    (hc : CountPrime Q e o c) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (cq : CountDvd Q e o c q) (ht : rc_count Q e o t) (ct : am_mul Q e o c t m)
    (ty : Within Q e o t y) (yc : Smaller Q e o y c) (cop : CountCoprime Q e o t q)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (pq : am_mul Q e o p q n) (qx : Within Q e o q x) :
    CountGCD Q e o m n c := by
  have nt : ¬ SameRow Q t o := fun to' => hc.2.2.1 (cop c hc.1 (cd_zero w hc.1 to') cq)
  obtain ⟨g,hg,_,yg⟩ := yc
  have tx := within_trans w (within_trans w ty ⟨g,hg,yg⟩)
    (within_trans w (divisor_within w hc.1 nq cq) qx)
  have cn := cd_trans w cq (show CountDvd Q e o q n from ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩)
  have miss : CountCoprime Q e o n t := by
    intro k hk kn kt
    rcases hs_row_cases w k e with ke|ne
    · exact ke
    have nk : ¬ SameRow Q k o := by
      obtain ⟨_,_,prod⟩ := kt
      exact fun ko => nt ((am_zero w prod).mpr (.inl ko))
    obtain ⟨r,hr,rk⟩ := count_prime_factor w hk nk ne
    have rt := cd_trans w rk kt
    have rx := within_trans w (divisor_within w hr.1 nt rt) tx
    have diff : ¬ SameRow Q p r := fun pr => read_no_back w xp
      (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pr⟩ rx)
    have rq := (count_euclid w hr hp.1 hq pq (cd_trans w rk kn)).resolve_left
      (op_distinct_free w hp hr diff)
    exact (hr.2.2.1 (cop r hr.1 rt rq)).elim
  have gcd := op_cofactor_gcd w (count_mul w hp.1 hq pq) hc.1 hc.2.1 cn ht ct miss
  exact ⟨hc.1,gcd.2.2.1,cn,fun r k s v z hr hk ks kv kz rs rv =>
    gcd.2.2.2 r k v s z hr hk kv ks kz rv rs⟩

#print axioms op_first_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
