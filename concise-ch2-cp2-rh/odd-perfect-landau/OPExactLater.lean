import OPExactTransfer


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


/-- Both the input and cofactor exceed the cutoff. The norm
    is composite even when the cutoff is zero. -/
def OPExactLater (Q : X → X → Prop) (e o d R m x n q : X) : Prop :=
  rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o m x ∧
    rc_count Q e o n ∧ (¬ SameRow Q n o) ∧ (¬ CountPrime Q e o n) ∧
    rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ Smaller Q e o m q ∧
    ∃ a p v z, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      CountPrime Q e o p ∧ Smaller Q e o x p ∧ am_mul Q e o p q n ∧
      am_mul Q e o R x v ∧ Smaller Q e o v p ∧ am_mul Q e o R q z ∧ Within Q e o z x

/-- Each divisor occurs in the given orientation at arbitrarily
    late composite marks. Both gcd readings use the same factor. -/
theorem op_exact_later {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hg : rc_count Q e o g) (gr : CountDvd Q e o g r)
    (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x n q, OPExactLater Q e o d R m x n q ∧ Smaller Q e o y x ∧
      CongruentCount Q e o g x y ∧ CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧
      ∀ i a, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m →
        CountGCD Q e o i g a → CountGCD Q e o i q a ∧ CountGCD Q e o i n a := by
  obtain ⟨x,u,n,p,q,v,z,l,hx,dx,mx,yx,xy,xx,ue,hp,xp,hq,pq,rx,vp,rq,zx,
    hl,gl,ml,no,rqg,rng,_,tests⟩ := op_exact_transfer w two hy dy yy ce hg gr hm hR nR dR
  have hn := rc_succ (count_mul w hx hx xx) ue
  have nn := roc_live w (count_mul w hx hx xx) ue
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have lq := divisor_within w hl nq ⟨g,hg,aq_comm w gl (cd_axis w hl)⟩
  have mq := (op_bound w hq hm).resolve_left (fun qm => read_no_back w ml (within_trans w lq qm))
  exact ⟨x,n,q,⟨hx,dx,mx,hn,nn,no,hq,nq,mq,u,p,v,z,xx,ue,hp,xp,pq,rx,vp,rq,zx⟩,
    yx,xy,rqg,rng,fun i a hi ni im => (tests i hi im).2.2 a ni⟩

theorem op_exact_reverse (gcd : CountGCD Q e o i g a) : CountGCD Q e o g i a :=
  ⟨gcd.1,gcd.2.2.1,gcd.2.1,fun c k x y z hc hk kx ky kz cx cy =>
    gcd.2.2.2 c k y x z hc hk ky kx kz cy cx⟩

#print axioms OPExactLater
#print axioms op_exact_later
#print axioms op_exact_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
