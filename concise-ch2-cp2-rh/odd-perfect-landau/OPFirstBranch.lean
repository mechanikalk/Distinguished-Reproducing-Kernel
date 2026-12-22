import OPOrbitFar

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


/-- The least prime c of the old cofactor q has one even input
    below c. All prime divisors of the new cofactor lie below c,
    so this step meets q exactly in c. Exclusion through b²+1
    keeps the new input above b. -/
theorem op_first_branch {B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b)
    (bb : am_mul Q e o b b u) (be : IntrinsicSum Q u e B)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (qn : CountDvd Q e o q n)
    (hc : CountPrime Q e o c) (cq : CountDvd Q e o c q)
    (least : ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r)
    (skipSmall : ∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y B → SameRow Q y e) :
    ∃ y i m t, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountDvd Q e o d y ∧
      Smaller Q e o y c ∧ am_mul Q e o y y i ∧ IntrinsicSum Q i e m ∧ rc_count Q e o t ∧
      am_mul Q e o c t m ∧ Within Q e o t y ∧ CountCoprime Q e o t q ∧
      CountGCD Q e o m q c ∧ (CountPrime Q e o m ↔ SameRow Q t e) ∧
      ∀ z j s, rc_count Q e o z → CountDvd Q e o d z → Smaller Q e o z c →
        am_mul Q e o z z j → IntrinsicSum Q j e s → CountDvd Q e o c s → SameRow Q z y := by
  have hd := rc_succ (count_one w) two
  have cn := cd_trans w cq qn
  have odd : ¬ CountDvd Q e o d c := fun dc =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) (cd_trans w dc cn)))
  obtain ⟨y,i,m,hy,ny,dy,yc,yy,ie,⟨t,ht,ct⟩,only⟩ :=
    op_single_root w two hc odd ⟨x,a,n,hx,xx,ae,cn⟩
  have bc := (op_bound w hc.1 (rc_succ (count_mul w hb hb bb) be)).resolve_left
    fun cb => hc.2.2.1 (skipSmall c hc.1 cq cb)
  have by' := op_space_above w hb hy bb be
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ hc bc ht yy ie ct
  obtain ⟨ty,_,_,test⟩ := op_large w hy ny yy ie hc yc ht ct
  have nt : ¬ SameRow Q t o := fun to' =>
    roc_live w (count_mul w hy hy yy) ie ((am_zero w ct).mpr (.inr to'))
  have cop : CountCoprime Q e o t q := by
    intro v hv vt vq
    rcases hs_row_cases w v e with ve|ne
    · exact ve
    have nv : ¬ SameRow Q v o := by
      obtain ⟨_,_,prod⟩ := vt
      exact fun vo => nt ((am_zero w prod).mpr (.inl vo))
    obtain ⟨r,hr,rv⟩ := count_prime_factor w hv nv ne
    have cr := least r hr (cd_trans w rv vq)
    have rt := divisor_within w hr.1 nt (cd_trans w rv vt)
    exact (read_no_back w yc (within_trans w cr (within_trans w rt ty))).elim
  have gcd := op_cofactor_gcd w hq hc.1 hc.2.1 cq ht ct
    (fun r hr rq rt => cop r hr rt rq)
  refine ⟨y,i,m,t,hy,by',dy,yc,yy,ie,ht,ct,ty,cop,?_,test,only⟩
  exact ⟨hc.1,gcd.2.2.1,cq,fun r k s v z hr hk ks kv kz rs rv =>
    gcd.2.2.2 r k v s z hr hk kv ks kz rv rs⟩

#print axioms op_first_branch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
