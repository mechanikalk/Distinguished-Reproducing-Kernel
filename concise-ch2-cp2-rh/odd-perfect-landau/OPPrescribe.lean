import OPRemoveGroup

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

/-- Prescribe the first shared prime and its even input. Matching p
    through m+r covers every prime of every preceding norm as well as
    the requested cutoff. The later norm is composite and all its prime
    divisors have occurred before. -/
theorem op_prescribe (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hp : CountPrime Q e o p) (yp : Smaller Q e o y p)
    (pr : CountDvd Q e o p r) (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧
      Smaller Q e o m x ∧ Smaller Q e o y x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      (¬ CountPrime Q e o b) ∧
      (∀ q, CountPrime Q e o q → CountDvd Q e o q b → Within Q e o q x) ∧
      CountDvd Q e o p b ∧
      (∀ q, CountPrime Q e o q → Within Q e o q m → CountDvd Q e o q b → SameRow Q q p) ∧
      (∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) ∧
      CountGCD Q e o b r p := by
  have hr := rc_succ (count_mul w hy hy yy) ce
  obtain ⟨j,mr⟩ := (an_group w).reversible.toProbeSum.total m r
  have mj : Within Q e o m j := ⟨r,hr,mr⟩
  have rj : Within Q e o r j := ⟨m,hm,an_swap w mr⟩
  obtain ⟨x,a,b,hx,dx,jx,yx,xx,ae,comp,pb,pattern,all⟩ :=
    op_repeat_divisor w two hy dy yy ce hp.1 hp.2.1 pr (count_add w hm hr mr)
  have hb := rc_succ (count_mul w hx hx xx) ae
  have mx := (op_bound w hx hm).resolve_left
    (fun xm => read_no_back w jx (within_trans w xm mj))
  have only : ∀ q, CountPrime Q e o q → Within Q e o q j → CountDvd Q e o q b →
      SameRow Q q p := by
    intro q hq qj qb
    obtain ⟨k,hk,qk⟩ := (pattern q hq qj).mp qb
    have ke := (hp.2.2.2 q k hq.1 hk qk).resolve_left hq.2.2.1
    exact am_rev (am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke)
  have first : ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v := by
    intro t u v ht dt ty tt ue i hi ib iv
    apply (hs_row_cases w i e).resolve_right
    intro ne
    have nv := roc_live w (count_mul w ht ht tt) ue
    have ni : ¬ SameRow Q i o := by
      obtain ⟨_,_,prod⟩ := iv
      exact fun io => nv ((am_zero w prod).mpr (.inl io))
    obtain ⟨q,hq,qi⟩ := count_prime_factor w hi ni ne
    have qv := cd_trans w qi iv
    obtain ⟨l,hl,_,tl⟩ := id ty
    have le : Within Q e o t y := ⟨l,hl,tl⟩
    obtain ⟨s,_,yt⟩ := cd_mul w hy ht
    have self : Within Q e o c c := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have uc := op_target_bound w ht le tt yt
      (op_target_bound w hy le (aq_comm w yt (cd_axis w ht)) yy self)
    have vr := (op_shift w (an_swap w ue) (an_swap w ce)).mpr uc
    have qj := within_trans w (divisor_within w hq.1 nv qv) (within_trans w vr rj)
    have pv := cd_move w qv (only q hq qj (cd_trans w qi ib)) am_refl
    exact read_no_back w yp ((op_earlier w two hy dy yy ce hp pr).mpr ⟨t,u,v,ht,dt,ty,tt,ue,pv⟩)
  exact ⟨x,a,b,hx,dx,mx,yx,xx,ae,comp,
    fun q hq qb => (op_earlier w two hx dx xx ae hq qb).mpr (all q hq qb),pb,
    fun q hq qm => only q hq (within_trans w qm mj),first,
    (op_first_gcd w two hb hy dy yy ce hp pb pr first).2.2.1⟩

#print axioms op_prescribe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
