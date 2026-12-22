import OPAheadWitness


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


/-- Starting strictly after m, scan only the even inputs up to
    a known hit. The first hit has no earlier one in this interval. -/
theorem op_ahead_first (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm' : rc_count Q e o m) (mx : Smaller Q e o m x)
    (hb : rc_count Q e o b) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e s)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b) (ps : CountDvd Q e o p s) :
    ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Within Q e o y x ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o q ∧
      CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
      ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t → Smaller Q e o t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v := by
  let Found (n : X) := ∃ y c r q, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧
    Within Q e o y n ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
    CountPrime Q e o q ∧ CountDvd Q e o q b ∧ CountDvd Q e o q r ∧
    ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t → Smaller Q e o t y →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v
  let Clear (n : X) := ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o m t →
    Within Q e o t n → am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v
  have self : ∀ y, Within Q e o y y :=
    fun _ => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have scan : Found x ∨ Clear x := by
    refine rc_induct hx (fun n => Found n ∨ Clear n) ?_ ?_
    · intro n no
      right
      rintro t u v ht _ _ ⟨k,hk,tk⟩ tt ue m hm _ ⟨j,hj,mj⟩
      have zo := (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl no).mp tk)).1
      have ev := (rc_add_zero w ((am_zero w tt).mpr (.inl zo))).mp (an_swap w ue)
      exact (factor_one w hm hj (am_move w mj am_refl am_refl (am_rev ev))).1
    intro n y hn ih ny
    rcases ih with ⟨z,c,r,q,hz,dz,mz,zn,zz,ce,hq,qb,qr,prior⟩|prev
    · exact .inl ⟨z,c,r,q,hz,dz,mz,within_trans w zn ⟨e,count_one w,ny⟩,zz,ce,hq,qb,qr,prior⟩
    have extend : (∀ t u v, CountDvd Q e o d t → Smaller Q e o m t → SameRow Q t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) → Clear y := by
      intro last t u v ht dt mt ty tt ue
      rcases odd_upper w ny ty with tn|eq
      · exact prev t u v ht dt mt tn tt ue
      exact last t u v dt mt eq tt ue
    have hy := rc_succ hn ny
    rcases op_bound w hy hm' with ym|my
    · exact .inr (extend (fun _ _ _ _ mt ty =>
        (read_no_back w mt (within_trans w
          ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ty⟩ ym)).elim))
    rcases cd_decide w (rc_succ (count_one w) two) hy with dy|miss
    · obtain ⟨c,hc,yy⟩ := cd_mul w hy hy
      obtain ⟨r,ce⟩ := (an_group w).reversible.toProbeSum.total c e
      obtain ⟨g,gcd⟩ := count_gcd w hb (rc_succ hc ce)
      rcases hs_row_cases w g e with ge|ne
      · right
        apply extend
        intro t u v _ _ ty tt ue m hm mb mv
        have uc := am_congr w tt yy ty ty
        have vr := (an_group w).single ((ag_rows w uc am_refl am_refl).mp ue) ce
        obtain ⟨k,hk,mk⟩ := count_greatest w gcd hm mb (cd_move w mv am_refl vr)
        exact (factor_one w hm hk (am_move w mk am_refl am_refl ge)).1
      have ng : ¬ SameRow Q g o := by
        obtain ⟨_,_,prod⟩ := gcd.2.2.1
        exact fun go => roc_live w hc ce ((am_zero w prod).mpr (.inl go))
      obtain ⟨q,hq,qg⟩ := count_prime_factor w gcd.1 ng ne
      refine .inl ⟨y,c,r,q,hy,dy,my,self y,yy,ce,hq,cd_trans w qg gcd.2.1,
        cd_trans w qg gcd.2.2.1,?_⟩
      intro t u v ht dt mt ty tt ue
      obtain ⟨k,hk,_,tk⟩ := id ty
      have tn := (odd_upper w ny (show Within Q e o t y from ⟨k,hk,tk⟩)).resolve_right
        (fun eq => read_no_back w ty ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
      exact prev t u v ht dt mt tn tt ue
    exact .inr (extend (fun _ _ _ dt _ ty => (miss (cd_move w dt am_refl ty)).elim))
  exact scan.resolve_right (fun clear => hp.2.2.1 (clear x a s hx dx mx (self x) xx ae p hp.1 pb ps))

#print axioms op_ahead_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
