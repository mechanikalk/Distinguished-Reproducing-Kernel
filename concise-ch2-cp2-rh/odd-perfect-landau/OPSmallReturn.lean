import OPThreePieces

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

/-- A divisor through the current input returns in full at an earlier
    even input below that divisor. The unit returns at zero. -/
theorem op_smaller_return (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hq : rc_count Q e o q) (qb : CountDvd Q e o q b) (qx : Within Q e o q x) :
    ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
      Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have nq : ¬ SameRow Q q o := by
    obtain ⟨_,_,prod⟩ := qb
    exact fun qo => roc_live w (count_mul w hx hx xx) ae ((am_zero w prod).mpr (.inl qo))
  rcases hs_row_cases w q e with qe|ne
  · exact ⟨o,o,e,rc_null am_refl,cd_zero w hd am_refl,⟨x,hx,nx,(zero x).1⟩,
      ⟨q,hq,nq,(zero q).1⟩,am_zero_left,(zero e).1,
      cd_move w (cd_self w (count_one w)) (am_rev qe) am_refl⟩
  have odd : ¬ CountDvd Q e o d q := by
    intro dq
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dq qb) ae
    exact am_one_live w (rc_injective w two (zero e).1 (factor_one w hd hj dj).1)
  obtain ⟨y,c,s,hy,_,dy,yq,yy,ce,qs⟩ :=
    op_even_divisor_root w two hq nq ne odd ⟨x,a,b,hx,xx,ae,qb⟩
  have yx := (op_bound w hx hy).resolve_left (fun xy => read_no_back w yq (within_trans w qx xy))
  exact ⟨y,c,s,hy,dy,yx,yq,yy,ce,qs⟩

/-- One earlier norm contains the entire cofactor, with all of its
    multiplicities. The prime beyond the input cannot occur there. -/
theorem op_whole_cofactor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q b) :
    ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
      Smaller Q e o y q ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountGCD Q e o s b q := by
  have qx := (op_large w hx nx xx ae hp xp hq pq).1
  have qp := aq_comm w pq (cd_axis w hq)
  obtain ⟨y,c,s,hy,dy,yx,yq,yy,ce,qs⟩ :=
    op_smaller_return w two hx nx dx xx ae hq ⟨p,hp.1,qp⟩ qx
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hx hx xx) ae ((am_zero w pq).mpr (.inr qo))
  have miss : ¬ CountDvd Q e o p s := fun ps =>
    read_no_back w xp ((op_earlier w two hx dx xx ae hp ⟨q,hq,pq⟩).mpr ⟨y,c,s,hy,dy,yx,yy,ce,ps⟩)
  refine ⟨y,c,s,hy,dy,yx,yq,yy,ce,op_cofactor_gcd w (rc_succ (count_mul w hy hy yy) ce)
    hq nq qs hp.1 qp ?_⟩
  rintro t ht ts ⟨j,hj,tj⟩
  apply (hp.2.2.2 t j ht hj tj).resolve_right
  intro je
  have pt := am_congr w tj (am_one_right w (cd_axis w ht)) am_refl je
  exact miss (cd_move w ts (am_rev pt) am_refl)

#print axioms op_smaller_return
#print axioms op_whole_cofactor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
