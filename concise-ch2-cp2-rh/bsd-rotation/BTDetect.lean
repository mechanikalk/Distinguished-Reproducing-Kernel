import BTSeparate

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

def BTDivisor (Q : X → X → Prop) (e o J g : X) : Prop :=
  rc_count Q e o g ∧ CountDvd Q e o g J

theorem bt_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hd : rc_count Q e o d) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (gj : CountDvd Q e o g J) :
    ∀ p, BTSample Q e o n q d p → ¬ CountDvd Q e o p g := by
  rintro p ⟨hp,_,pq,pd,_⟩ hit
  exact bt_miss w (count_prime_three w two (an_swap w en)) hp pq hd pd qd Ad (cd_trans w hit gj)

theorem bt_join (w : rw_marked Q e o f M D P)
    (left : BFBy Q e o g r) (right : BFBy Q e o k s)
    (gk : am_mul Q e o g k b) (rs : am_mul Q e o r s t) : BFBy Q e o b t := by
  obtain ⟨x,⟨u,hu,uu⟩,gx⟩ := left
  obtain ⟨y,⟨v,hv,vv⟩,ky⟩ := right
  obtain ⟨z,xy,_⟩ := am_total w (am_closed w uu (zr_axis w hu)) y
  obtain ⟨a,uv,_⟩ := am_total w (zr_axis w hu) v
  exact ⟨z,⟨a,zr_mul w hu hv uv,rr_square_product w uu vv uv xy⟩,
    aq_quad w gx ky gk xy rs⟩

/-- Three comparisons of coefficients at possibly different primes
    suffice to obstruct generation by one seed together with the anchor. -/
theorem bt_detect (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (nr : ¬ SameRow Q r o) (ns : ¬ SameRow Q s o)
    (dg : BTDivisor Q e o J g) (left : BFBy Q e o g r)
    (dk : BTDivisor Q e o J k) (right : BFBy Q e o k s)
    (cg : BTChange Q e o n q d g) (ck : BTChange Q e o n q d k)
    (diff : BTDifferent Q e o n q d g k) : BNDistinct Q e o q r s := by
  have three := count_prime_three w two (an_swap w en)
  have law : BNLaw Q e o (BNBase Q e o q) :=
    bn_lift w (bn_square w) (zr_whole w (.inl three.1)) three.2.1
  have fg := bt_free w two en hd qd Ad dg.2
  have fk := bt_free w two en hd qd Ad dk.2
  obtain ⟨b,hb,gk⟩ := cd_mul w dg.1 dk.1
  have fb := fun p (sp : BTSample Q e o n q d p) hit =>
    (count_euclid w sp.1 dg.1 dk.1 gk hit).elim (fg p sp) (fk p sp)
  have cb := (bt_different w hi prime two en nn hd qd Ad dg.1 dg.2 dk.1 dk.2 gk).mp diff
  obtain ⟨_,⟨_,hu,uu⟩,gx⟩ := id left
  obtain ⟨t,rs,_⟩ := am_total w (am_closed w gx (am_closed w uu (zr_axis w hu))) s
  exact ⟨nr,ns,
    fun h => bt_stable w hi prime two en nn hd dg.1 fg ((bt_by w law nr left).mp h) cg,
    fun h => bt_stable w hi prime two en nn hd dk.1 fk ((bt_by w law ns right).mp h) ck,
    t,rs,fun h => bt_stable w hi prime two en nn hd hb fb
      ((bt_by w law (aq_live w rs nr ns) (bt_join w left right gk rs)).mp h) cb⟩

#print axioms BTDivisor
#print axioms bt_free
#print axioms bt_join
#print axioms bt_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
