import BCvLiftProduct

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- One further disjoint prime hit strengthens the multiplier on the
    same coefficient by one. The old bound is needed only at cofactors
    that still carry every old hit of this input. -/
theorem bcv_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hj : rc_count Q e o j) (dj : Within Q e o d j) (jk : IntrinsicSum Q j e k)
    (_hh : rc_count Q e o h) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (avoid : BSpAvoid Q e o h t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hit : ¬ BSpAvoid Q e o t n)
    (saving : ∀ p m a z l, CountPrime Q e o p → CountDvd Q e o p t →
      rc_count Q e o m → ¬ SameRow Q m o → CountDvd Q e o p m → G m a →
      am_mul Q e o s a z → am_mul Q e o d m l → Box Q e o z l)
    (old : ∀ q b y r, rc_count Q e o q → ¬ SameRow Q q o →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p h →
        CountDvd Q e o p q) →
      G q b → am_mul Q e o j b y → am_mul Q e o d q r → Box Q e o y r)
    (nx : G n x) (kx : am_mul Q e o k x y) (dn : am_mul Q e o d n r) :
    Box Q e o y r := by
  obtain ⟨p,hp,pt,pn⟩ := bcv_lift_prime w ht nt hn hit
  obtain ⟨i,m,q,block⟩ := bx_block_exists w hn nn hp pn
  have keep := bcv_lift_retain w avoid pt block
  obtain ⟨hm,nm,_,_,_,pm,_⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hq,pq,mq⟩ := block
  have nq := fun qo => pq (cd_zero w hp.1 qo)
  obtain ⟨a,ma⟩ := data.1 m hm nm
  obtain ⟨b,qb⟩ := data.1 q hq nq
  obtain ⟨u,sa,_⟩ := am_total w (cd_axis w (rc_succ hd ds)) a
  obtain ⟨v,jb,_⟩ := am_total w (cd_axis w hj) b
  obtain ⟨l,_,dm⟩ := cd_mul w hd hm
  obtain ⟨z,_,dq⟩ := cd_mul w hd hq
  exact bcv_lift_product w hd nd ds hj dj jk hn (data.2.1 n x hn nn nx) mq
    (fac p i m q n a b x hp pow hq pq mq ma qb nx) sa jb dm dq
    (saving p m a u l hp pt hm nm pm ma sa dm) (old q b v z hq nq keep qb jb dq) kx dn

#print axioms bcv_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
