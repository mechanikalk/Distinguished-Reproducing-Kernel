import OPExactExtend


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


/-- For an even input y choose any divisor g of its norm r.
    The very same later composite mark has gcd g with r and
    reproduces every divisibility and gcd test through m on both
    its norm and the cofactor below the mark. -/
theorem op_exact_transfer {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hg : rc_count Q e o g) (gr : CountDvd Q e o g r)
    (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x u n p q v z l, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      Smaller Q e o m x ∧ Smaller Q e o y x ∧ CongruentCount Q e o g x y ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o R x v ∧ Smaller Q e o v p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
      rc_count Q e o l ∧ am_mul Q e o g l q ∧ Smaller Q e o m l ∧
      (¬ CountPrime Q e o n) ∧ CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧
      (∀ i, CountPrime Q e o i → Within Q e o i m → ¬ CountDvd Q e o i l) ∧
      ∀ i, rc_count Q e o i → Within Q e o i m →
        (CountDvd Q e o i q ↔ CountDvd Q e o i g) ∧
        (CountDvd Q e o i n ↔ CountDvd Q e o i g) ∧
        ∀ a, (¬ SameRow Q i o) → CountGCD Q e o i g a →
          CountGCD Q e o i q a ∧ CountGCD Q e o i n a := by
  have one := count_one w
  have hd := rc_succ one two
  have de : ¬ SameRow Q d e := fun eq => am_one_live w
    (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have odd : ¬ CountDvd Q e o d g := fun dg => de
    ((op_column_omit w hy dy yy ce).1 d hd (cd_self w hd) (cd_trans w dg gr))
  have hc := count_mul w hy hy yy
  have hr := rc_succ hc ce
  have nr := roc_live w hc ce
  obtain ⟨b,hb,gb⟩ := id gr
  have ng : ¬ SameRow Q g o := fun go' => nr ((am_zero w gb).mpr (.inl go'))
  obtain ⟨s,_,gg⟩ := cd_mul w hg hg
  obtain ⟨Z,I,B,hZ,zy,zz,ie,bg⟩ := op_exact_adjust w two hy dy yy ce hg ng hb gb gg
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,my⟩ := plus m y
  obtain ⟨K,lr⟩ := plus L r
  have hL := count_add w hm hy my
  have hK := count_add w hL hr lr
  have mk := within_trans w ⟨y,hy,my⟩ (show Within Q e o L K from ⟨r,hr,lr⟩)
  have yk := within_trans w ⟨m,hm,an_swap w my⟩ (show Within Q e o L K from ⟨r,hr,lr⟩)
  have rk : Within Q e o r K := ⟨L,hL,an_swap w lr⟩
  have gk := within_trans w (divisor_within w hg nr gr) rk
  obtain ⟨A,U,N,T,ha,na,ka,da,az,aa,ae,ht,_,gt,_,free⟩ :=
    op_exact_free w two hg ng odd gg hZ zz ie bg hK
  have ay := residue_trans w hg (crt_restrict w hg ng ⟨g,hg,gg⟩ az) zy
  obtain ⟨x,u,n,p,q,v,z,l,hx,dx,kx,xa,xx,ue,hp,xp,hq,pq,rx,vp,rq,zx,hl,nl,gl,kl,no,miss⟩ :=
    op_exact_extend w two hg ng hK gk ha na da ka aa ae ht gt free hR nR dR
  obtain ⟨D',hD,lp⟩ := cd_mul w hl hp.1
  have nD := aq_live w lp nl hp.2.1
  have gd := op_reassociate w gl lp (aq_comm w pq (cd_axis w hq))
  have all : ∀ i, CountPrime Q e o i → Within Q e o i K → ¬ CountDvd Q e o i D' := by
    intro i hi ik id'
    have ip := (count_euclid w hi hl hp.1 lp id').resolve_left (miss i hi ik)
    obtain ⟨j,hj,ij⟩ := ip
    have je := (hp.2.2.2 i j hi.1 hj ij).resolve_left hi.2.2.1
    have pi' := am_congr w ij (am_one_right w (cd_axis w hi.1)) am_refl je
    obtain ⟨k,hk,_,ks⟩ := id kx
    exact read_no_back w xp (within_trans w
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pi'⟩ (within_trans w ik ⟨k,hk,ks⟩))
  have gcd : CountGCD Q e o r g g := by
    refine ⟨hg,gr,cd_self w hg,?_⟩
    intro i j a k f' _ _ _ jk jf _ ik
    exact cd_move w ik am_refl (am_congr w jk jf am_refl am_refl)
  refine ⟨x,u,n,p,q,v,z,l,hx,dx,op_limit_strict w hm hx mk kx,op_limit_strict w hy hx yk kx,
    residue_trans w hg xa ay,xx,ue,hp,xp,hq,pq,rx,vp,rq,zx,hl,gl,op_limit_strict w hm hl mk kl,no,
    op_exact_gcd w hg ng hl nl gl hK miss hr nr rk hg gcd,
    op_exact_gcd w hg ng hD nD gd hK all hr nr rk hg gcd,
    fun i hi im => miss i hi (within_trans w im mk),?_⟩
  intro i hi im
  have ik := within_trans w im mk
  exact ⟨op_exact_tests w hg ng hl nl gl hK miss hi ik,op_exact_tests w hg ng hD nD gd hK all hi ik,
    fun a ni test => ⟨op_exact_gcd w hg ng hl nl gl hK miss hi ni ik test.1 test,
      op_exact_gcd w hg ng hD nD gd hK all hi ni ik test.1 test⟩⟩

#print axioms op_exact_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
