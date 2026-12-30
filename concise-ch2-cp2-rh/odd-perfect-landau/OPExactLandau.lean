import OPExactSplit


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


/-- Test two later composite marks using the four readings on
    which the two gcd comparisons agree. -/
def OPExactJoint (Q : X → X → Prop) (e o d R m y r : X) : Prop :=
  ∀ x n q z b s u v a, OPExactLater Q e o d R m x n q → OPExactLater Q e o d R m z b s →
    Smaller Q e o y x → Smaller Q e o x z → am_mul Q e o q s u → am_mul Q e o n b v →
    CountDvd Q e o a r → CountGCD Q e o q s a → CountGCD Q e o q b a →
    CountGCD Q e o n s a → CountGCD Q e o n b a →
    CountDvd Q e o r u → CountDvd Q e o r v →
      (CountDvd Q e o r q ∨ CountDvd Q e o r s) ∧ (CountDvd Q e o r n ∨ CountDvd Q e o r b)

/-- Primality forces agreement for all marked pairs. For the converse
    recover a single pair that splits both readings at once. -/
theorem op_exact_decide {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    CountPrime Q e o r ↔ OPExactJoint Q e o d R m y r := by
  constructor
  · rintro prime x n q z b s u v a ⟨_,_,_,hn,_,_,hq,_⟩ ⟨_,_,_,hb,_,_,hs,_⟩ _ _ qs nb _ _ _ _ _ ru rv
    exact ⟨count_euclid w prime hq hs qs ru,count_euclid w prime hn hb nb rv⟩
  intro all
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨z,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  rcases op_dichotomy w hi hy ny yy ce yi with prime|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,no⟩
  · exact prime
  obtain ⟨x,n,q,t,b,s,u,v,a,left,right,yx,xt,qs,nb,ru,rv,rq,rs,_,_,ar,aq,ab,an,at'⟩ :=
    op_exact_split w two hy ny dy yy ce no hm hR nR dR
  exact ((all x n q t b s u v a left right yx xt qs nb ar aq ab an at' ru rv).1.elim rq rs).elim

/-- Even when the cutoff and scale may be chosen after y, avoiding
    such a pair at unbounded y is exactly the prime norm question. -/
theorem op_exact_landau (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ y c r R m, rc_count Q e o y ∧ CountDvd Q e o d y ∧
      Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      rc_count Q e o R ∧ (¬ SameRow Q R o) ∧ CountDvd Q e o d R ∧ rc_count Q e o m ∧
      OPExactJoint Q e o d R m y r) := by
  constructor
  · intro many b hb
    have one := count_one w
    have hd := rc_succ one two
    have nd := roc_live w one two
    obtain ⟨t,be⟩ := (an_group w).reversible.toProbeSum.total b e
    obtain ⟨y,c,r,hy,ty,yy,ce,prime⟩ := many t (rc_succ hb be)
    have ey := op_limit_strict w one hy ⟨b,hb,an_swap w be⟩ ty
    have ny := op_pow_positive w ey
    have dy := (cd_decide w hd hy).resolve_right fun odd => read_no_back w ey
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hy odd yy ce).2.mp prime)⟩
    exact ⟨y,c,r,d,b,hy,dy,op_limit_strict w hb hy ⟨e,one,be⟩ ty,yy,ce,hd,nd,cd_self w hd,hb,
      (op_exact_decide w two hy ny dy yy ce hb hd nd (cd_self w hd)).mp prime⟩
  intro pass b hb
  obtain ⟨y,c,r,R,m,hy,dy,by',yy,ce,hR,nR,dR,hm,test⟩ := pass b hb
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w by' ⟨b,hb,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  exact ⟨y,c,r,hy,by',yy,ce,(op_exact_decide w two hy ny dy yy ce hm hR nR dR).mpr test⟩

#print axioms OPExactJoint
#print axioms op_exact_decide
#print axioms op_exact_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
