import OPFiveFar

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

/-- The first common prime need not exhaust the first norm, even
    arbitrarily far out. Fix y first, then prescribe the common prime
    beyond any second bound, excluding all other primes up to it. -/
theorem op_partial (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (ten : IntrinsicSum Q g g i)
    (hm : rc_count Q e o m) :
    ∃ y c s p q h r k, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ (¬ CountPrime Q e o s) ∧
      CountPrime Q e o p ∧ Smaller Q e o y p ∧ CongruentCount Q e o g p l ∧
      rc_count Q e o q ∧ am_mul Q e o p q s ∧ (¬ SameRow Q q e) ∧
      rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
      IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
      CountDvd Q e o d k ∧ Within Q e o i k ∧
      ∀ n, rc_count Q e o n → ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        Smaller Q e o n x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
        (¬ CountPrime Q e o b) ∧
        (∀ z, CountPrime Q e o z → CountDvd Q e o z b → Within Q e o z x) ∧
        (∀ z, CountPrime Q e o z → Within Q e o z n → CountDvd Q e o z b → SameRow Q z p) ∧
        (∀ j u v, rc_count Q e o j → CountDvd Q e o d j → Smaller Q e o j y →
          am_mul Q e o j j u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
        CountGCD Q e o b s p ∧ CountCoprime Q e o b q ∧ ¬ CountDvd Q e o s b := by
  obtain ⟨y,c,s,p,q,hy,my,dy,yy,ce,hp,yp,pl,hq,pq,qy,test⟩ :=
    op_five_far w two three four five hm
  obtain ⟨ne,h,r,k,_,_,_,_,hh,hr,hk,qh,yr,kr,_,_,_,_,_,_,dk,ik⟩ :=
    op_five_gap w two three four five ten hy dy yy ce hp yp pl hq pq qy
  refine ⟨y,c,s,p,q,h,r,k,hy,my,dy,yy,ce,fun prime => ne (test.mp prime),
    hp,yp,pl,hq,pq,ne,hh,hr,hk,qh,yr,kr,dk,ik,?_⟩
  intro n hn
  have ps : CountDvd Q e o p s := ⟨q,hq,pq⟩
  obtain ⟨x,a,b,hx,dx,nx,yx,xx,ae,comp,old,pb,only,first,gcd⟩ :=
    op_prescribe w two hy dy yy ce hp yp ps hn
  have hb := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨_,_,_,cop⟩ := op_first_gcd w two hb hy dy yy ce hp pb ps first
  exact ⟨x,a,b,hx,dx,nx,yx,xx,ae,comp,old,only,first,gcd,cop q hq pq,
    fun sb => ne ((op_first_full w hp gcd hq pq).mp sb)⟩

#print axioms op_partial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
