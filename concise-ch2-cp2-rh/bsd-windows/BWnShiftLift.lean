import BWnShiftSaving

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
variable {F G R : X → X → Prop} {A B h g : X}

/-- At the new prime only a single pure power needs a saving. Charge
    the global linear constant c once, to the cofactor of this power. -/
theorem bwn_shift_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hc : rc_count Q e o c) (dc : am_mul Q e o d c g)
    (hj : rc_count Q e o j) (dj : Within Q e o d j) (jk : IntrinsicSum Q j e k)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (avoid : BSpAvoid Q e o h t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hit : ¬ BSpAvoid Q e o t n)
    (saving : ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ∀ i m x y z, rpow_at Q e o p i m → ¬ SameRow Q i o → G m x →
        am_mul Q e o s x y → am_mul Q e o d m z → Box Q e o y z)
    (old : ∀ q b y r, rc_count Q e o q → ¬ SameRow Q q o →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p h →
        CountDvd Q e o p q) →
      G q b → am_mul Q e o j b y → am_mul Q e o g q r → Box Q e o y r)
    (nx : G n x) (kx : am_mul Q e o k x y) (gn : am_mul Q e o g n r) :
    Box Q e o y r := by
  obtain ⟨p,hp,pt,pn⟩ := bcv_lift_prime w ht nt hn hit
  obtain ⟨i,m,q,block⟩ := bx_block_exists w hn nn hp pn
  have keep := bcv_lift_retain w avoid pt block
  obtain ⟨hm,nm,_⟩ := bx_block_info w block
  obtain ⟨_,ni,pow,hq,pq,mq⟩ := block
  have nq := fun qo => pq (cd_zero w hp.1 qo)
  obtain ⟨a,ma⟩ := data.1 m hm nm
  obtain ⟨b,qb⟩ := data.1 q hq nq
  obtain ⟨u,sa,_⟩ := am_total w (cd_axis w (rc_succ hd ds)) a
  obtain ⟨v,jb,_⟩ := am_total w (cd_axis w hj) b
  obtain ⟨l,_,dm⟩ := cd_mul w hd hm
  obtain ⟨z,_,gq⟩ := cd_mul w (count_mul w hd hc dc) hq
  obtain ⟨Q',_,cq⟩ := cd_mul w hc hq
  obtain ⟨N',hN,cn⟩ := cd_mul w hc hn
  exact bcv_lift_product w hd nd ds hj dj jk hN (data.2.1 n x hn nn nx)
    (packet_commute w cq mq cn) (fac p i m q n a b x hp pow hq pq mq ma qb nx)
    sa jb dm (bhc_assoc w dc cq gq) (saving p hp pt i m a u l pow ni ma sa dm)
    (old q b v z hq nq keep qb jb gq) kx (bhc_assoc w dc cn gn)

#print axioms bwn_shift_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
