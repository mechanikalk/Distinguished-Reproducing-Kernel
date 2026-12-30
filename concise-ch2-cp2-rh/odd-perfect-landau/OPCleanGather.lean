import OPCleanWindow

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


/-- Select H distinct marks in one interval beyond b. The actual
    norms as well as the residuals have no squared prime divisor.
    The three-norm test still distinguishes a unit from a split. -/
theorem op_clean_gather {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) (dh : Within Q e o d H) :
    ∃ W, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ ∀ b, rc_count Q e o b →
      ∃ A C S v, rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ OPRowProduct Q e o S H v ∧
        (∀ p, S p → CountPrime Q e o p ∧ ∃ q x a n, rc_count Q e o q ∧ OPClean Q e o q ∧
          rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o A x ∧ Within Q e o x C ∧
          CountDvd Q e o d x ∧ Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
          am_mul Q e o p q n ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e)) ∧
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d v S) ∧
        ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d v S) := by
  obtain ⟨_,_,_,_,_,_,_,W,_,_,_,_,_,_,_,_,_,_,hW,nW,choose⟩ :=
    op_clean_window w two three four hH
  refine ⟨W,hW,nW,?_⟩
  intro b hb
  obtain ⟨_,_,next⟩ := choose e (count_one w) (am_one_live w)
  obtain ⟨Z,hZ,_,scan⟩ := next b hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,A,C,S,v,hA,aw,_,prod,all,apart,avoid⟩ :=
    scan Z hZ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  refine ⟨A,C,S,v,hA,aw,prod,?_,apart,op_trio_marks w two prod dh ?_ avoid⟩
  · intro p sp
    obtain ⟨q,⟨⟨hp,hq,_⟩,_,⟨x,a,n,hx,bx,ax,xc,dx,xp,xx,ae,pq⟩,_⟩,clean,_⟩ := all p sp
    have nx : ¬ SameRow Q x o := fun xo =>
      read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    obtain ⟨_,miss,_,test⟩ := op_large w hx nx xx ae hp xp hq pq
    exact ⟨hp,q,x,a,n,hq,clean,hx,bx,ax,xc,dx,xp,xx,ae,pq,(op_clean_norm w hp hq pq miss).mp clean,test⟩
  intro p sp
  obtain ⟨q,entry,_⟩ := all p sp
  exact ⟨q,entry.1⟩

/-- In particular a squarefree norm with a prime above the input
    exists past every bound. Its residual need not be the unit. -/
theorem op_clean_far (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ x a n p q, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountEven Q e o x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ OPClean Q e o n ∧
      CountPrime Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      OPClean Q e o q ∧ (CountPrime Q e o n ↔ SameRow Q q e) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨_,_,_,choose⟩ := op_clean_gather w two three four (rc_succ (count_one w) two)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨_,_,S,_,_,_,prod,all,_⟩ := choose b hb
  obtain ⟨p,sp⟩ := op_crowd_row prod (roc_live w (count_one w) two)
  obtain ⟨hp,q,x,a,n,hq,cq,hx,bx,_,_,⟨i,hi,di⟩,xp,xx,ae,pq,cn,test⟩ := all p sp
  exact ⟨x,a,n,p,q,hx,bx,⟨i,hi,(ri_double w two).mp di⟩,xx,ae,cn,hp,xp,hq,pq,cq,test⟩

#print axioms op_clean_gather
#print axioms op_clean_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
