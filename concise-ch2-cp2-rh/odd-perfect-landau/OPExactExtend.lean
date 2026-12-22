import OPExactTests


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


/-- Preserve the exact factor g. Taking tests through gm
    excludes every small prime from the quotient after cancellation,
    including primes which divide g itself. -/
theorem op_exact_extend {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hm : rc_count Q e o m) (gm : Within Q e o g m)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (da : CountDvd Q e o d a)
    (ma : Smaller Q e o m a) (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (ht : rc_count Q e o t) (gt : am_mul Q e o g t b)
    (free : ∀ i, CountPrime Q e o i → Within Q e o i m → ¬ CountDvd Q e o i t)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x u n p q v z l, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      Smaller Q e o m x ∧ CongruentCount Q e o g x a ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o R x v ∧ Smaller Q e o v p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
      rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ am_mul Q e o g l q ∧
      Smaller Q e o m l ∧ (¬ CountPrime Q e o n) ∧
      ∀ i, CountPrime Q e o i → Within Q e o i m → ¬ CountDvd Q e o i l := by
  have hs := count_mul w ha ha aa
  have nb := roc_live w hs ae
  obtain ⟨K,hK,gk⟩ := cd_mul w hg hm
  obtain ⟨h,x,u,n,p,q,v,z,_,bh,ah,hx,dx,ax,_,xx,ue,hp,xp,hq,pq,rx,vp,rq,zx,bq,tests⟩ :=
    op_shift_lift w two ha na da aa ae hK hR nR dR
  have gb : CountDvd Q e o g b := ⟨t,ht,gt⟩
  obtain ⟨j,hj,gj⟩ := cd_trans w gb bh
  have xa := residue_symm (residue_add_multiple w ha hg ng hj gj ah)
  obtain ⟨l,hl,gl⟩ := cd_trans w gb bq
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hx hx xx) ue ((am_zero w pq).mpr (.inr qo))
  have nl : ¬ SameRow Q l o := fun lo => nq ((am_zero w gl).mpr (.inr lo))
  have miss : ∀ i, CountPrime Q e o i → Within Q e o i m → ¬ CountDvd Q e o i l := by
    intro i hi im il
    obtain ⟨f',hf,gi⟩ := cd_mul w hg hi.1
    obtain ⟨k,hk,ik⟩ := il
    have fq : CountDvd Q e o f' q := ⟨k,hk,am_compose w gi ik gl⟩
    have fb := (tests f' hf (aq_live w gi ng hi.2.1) (op_within_mul w hg im gi gk)).2.1.mpr fq
    exact free i hi im (op_unscale w ng hi.1 gi gt fb)
  have ab := within_trans w (divisor_within w ha (aq_live w aa na na) ⟨a,ha,aa⟩)
    (show Within Q e o s b from ⟨e,count_one w,ae⟩)
  have ne : ¬ SameRow Q t e := fun te => read_no_back w ma
    (within_trans w ab (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_congr w gt (am_one_right w (cd_axis w hg)) am_refl te)⟩ gm))
  obtain ⟨i,hi,it⟩ := count_prime_factor w ht (fun to' => nb ((am_zero w gt).mpr (.inr to'))) ne
  have il := cd_trans w it (op_unscale w ng ht gt gl bq)
  have ml := (op_bound w hl hm).resolve_left fun lm =>
    miss i hi (within_trans w (divisor_within w hi.1 nl il) lm) il
  obtain ⟨k,hk,_,mk⟩ := ma
  have mx := op_limit_strict w hm hx ⟨k,hk,mk⟩ ax
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w mx ⟨m,hm,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  refine ⟨x,u,n,p,q,v,z,l,hx,dx,mx,xa,xx,ue,hp,xp,hq,pq,rx,vp,rq,zx,hl,nl,gl,ml,?_,miss⟩
  intro prime
  have qe := (op_large w hx nx xx ue hp xp hq pq).2.2.2.mp prime
  obtain ⟨j',hj',ij⟩ := cd_move w (cd_trans w il
    ⟨g,hg,aq_comm w gl (cd_axis w hl)⟩) am_refl qe
  exact hi.2.2.1 (factor_one w hi.1 hj' ij).1

#print axioms op_exact_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
