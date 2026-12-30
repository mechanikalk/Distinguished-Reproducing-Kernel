import OPFirstCommon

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


/-- Excluding divisors through b²+1 keeps the shared smaller input
    above b. With a nonunit cofactor, every marked norm has exactly
    the same common divisor with the norm of that input. -/
theorem op_first_family {T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o) :
    ∃ u B R Z q S z, am_mul Q e o b b u ∧ IntrinsicSum Q u e B ∧
      rc_count Q e o R ∧ Within Q e o T R ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      OPClean Q e o q ∧
      (∀ a, rc_count Q e o a → CountDvd Q e o a q → Within Q e o a B → SameRow Q a e) ∧
      OPRowProduct Q e o S T z ∧ (∀ p, S p → OPLogMark Q e o d b R Z o Z p q) ∧
      (SameRow Q q e ∨ ∃ c y i m t, CountPrime Q e o c ∧ CountDvd Q e o c q ∧
        (∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r) ∧
        rc_count Q e o y ∧ Smaller Q e o b y ∧ CountDvd Q e o d y ∧
        Smaller Q e o y c ∧ am_mul Q e o y y i ∧ IntrinsicSum Q i e m ∧ rc_count Q e o t ∧
        am_mul Q e o c t m ∧ Within Q e o t y ∧ CountCoprime Q e o t q ∧
        CountGCD Q e o m q c ∧ (CountPrime Q e o m ↔ SameRow Q t e) ∧
        (∀ v j s, rc_count Q e o v → CountDvd Q e o d v → Smaller Q e o v c →
          am_mul Q e o v v j → IntrinsicSum Q j e s → CountDvd Q e o c s → SameRow Q v y) ∧
        ∀ p, S p → ∃ x a n j k h, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
          Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
          am_mul Q e o R x j ∧ Smaller Q e o j p ∧ am_mul Q e o R q k ∧ Within Q e o k x ∧
          am_mul Q e o R y h ∧ Smaller Q e o h x ∧ Within Q e o x Z ∧ OPClean Q e o n ∧
          CountGCD Q e o m n c) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t',three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t' e
  obtain ⟨u,hu,bb⟩ := cd_mul w hb hb
  obtain ⟨_,_,_,choose⟩ := op_rough_window w two three four
  obtain ⟨B,_,_,_,be,_,_,_,_,scan⟩ := choose u hu
  obtain ⟨_,_,Z,R,q,S,z,_,_,_,hR,tr,hq,nq,clean,skipSmall,rows,each⟩ := scan T hT nT
  have marks : ∀ p, S p → OPLogMark Q e o d b R Z o Z p q := by
    intro p sp
    obtain ⟨hp,hq',x,a,n,j,k,hx,ux,rest⟩ := each p sp
    exact ⟨hp,hq',x,a,n,j,k,hx,op_limit_strict w hb hx (count_square_bound w hb bb) ux,rest⟩
  refine ⟨u,B,R,Z,q,S,z,bb,be,hR,tr,hq,nq,clean,skipSmall,rows,marks,?_⟩
  rcases hs_row_cases w q e with qe|ne
  · exact .inl qe
  obtain ⟨c,hc,cq,least⟩ := op_contact_least w hq nq ne
  obtain ⟨p,sp⟩ := op_crowd_row rows nT
  obtain ⟨hp,_,x,a,n,_,_,hx,_,_,_,dx,_,xx,ae,pq,_⟩ := marks p sp
  have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  obtain ⟨y,i,m,t,hy,by',dy,yc,yy,ie,ht,ct,ty,cop,gcd,test,only⟩ :=
    op_first_branch w two hb bb be hx dx xx ae hq qn hc cq least skipSmall
  have nR : ¬ SameRow Q R o := by
    intro ro
    obtain ⟨v,hv,tv⟩ := tr
    exact nT (ro_proper w (roc_nonnegative w hT) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl ro).mp tv)).1
  exact .inr ⟨c,y,i,m,t,hc,cq,least,hy,by',dy,yc,yy,ie,ht,ct,ty,cop,gcd,test,only,
    fun r sr => op_first_common w hR nR hc nq cq hy ht ct ty yc cop (marks r sr)⟩

#print axioms op_first_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
