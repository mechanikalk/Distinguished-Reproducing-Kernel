import OPRepeatPattern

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

/-- The earlier value divides the composite target. If all smaller
    even readings miss the target, they also miss the earlier value.
    Conversely a prime value can be retained while forcing every
    prime of the target to occur before its input. -/
theorem op_full_hits (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ m, rc_count Q e o m → ∃ y c r, rc_count Q e o y ∧ Smaller Q e o m y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o r) ↔
    (∀ m, rc_count Q e o m →
      ∃ x a b y c r, rc_count Q e o x ∧ CountDvd Q e o d x ∧
        am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
        (∀ l, CountPrime Q e o l → CountDvd Q e o l b → Within Q e o l x) ∧
        rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o m y ∧ Smaller Q e o y x ∧
        am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountDvd Q e o r b ∧
        ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
          am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v) := by
  constructor
  · intro many m hm
    obtain ⟨j,mj⟩ := (an_group w).reversible.toProbeSum.total m e
    obtain ⟨y,c,r,hy,jy,yy,ce,prime⟩ := many j (rc_succ hm mj)
    have my := (op_bound w hy hm).resolve_left
      (fun ym => read_no_back w jy (within_trans w ym ⟨e,count_one w,mj⟩))
    have ny : ¬ SameRow Q y o := by
      rintro yo
      obtain ⟨l,hl,nl,ml⟩ := id my
      exact nl (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hl)
        ((ag_rows w am_refl am_refl yo).mp ml)).2
    have dy := (cd_decide w (rc_succ (count_one w) two) hy).resolve_right
      (fun odd => read_no_back w jy ⟨m,hm,(ag_rows w
        (am_rev ((op_square_odd w two hy odd yy ce).2.mp prime)) am_refl am_refl).mp (an_swap w mj)⟩)
    obtain ⟨x,a,b,hx,dx,_,yx,xx,ae,comp,rb,match',all⟩ :=
      op_repeat_pattern w two hy dy yy ce prime.1
    refine ⟨x,a,b,y,c,r,hx,dx,xx,ae,comp,fun l hl lb =>
      (op_earlier w two hx dx xx ae hl lb).mpr (all l hl lb),hy,dy,my,yx,yy,ce,rb,?_⟩
    intro t u v ht dt ty tt ue z hz zb zv
    apply (hs_row_cases w z e).resolve_right
    intro ne
    have nv := roc_live w (count_mul w ht ht tt) ue
    have nz : ¬ SameRow Q z o := by
      obtain ⟨_,_,prod⟩ := zv
      exact fun zo => nv ((am_zero w prod).mpr (.inl zo))
    obtain ⟨p,hp,pz⟩ := count_prime_factor w hz nz ne
    have pv := cd_trans w pz zv
    obtain ⟨k,hk,_,tk⟩ := id ty
    have le : Within Q e o t y := ⟨k,hk,tk⟩
    obtain ⟨l,_,yt⟩ := cd_mul w hy ht
    have self : Within Q e o c c := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have uc := op_target_bound w ht le tt yt
      (op_target_bound w hy le (aq_comm w yt (cd_axis w ht)) yy self)
    have vr := (op_shift w (an_swap w ue) (an_swap w ce)).mpr uc
    have pr := (match' p hp (within_trans w (divisor_within w hp.1 nv pv) vr)).mp (cd_trans w pz zb)
    exact hp.2.2.1 ((op_history w two hy ny dy yy ce).mp prime t u v ht dt ty tt ue p hp.1 pr pv)
  intro many m hm
  obtain ⟨_,_,b,y,c,r,_,_,_,_,_,_,hy,dy,my,_,yy,ce,rb,first⟩ := many m hm
  have ny : ¬ SameRow Q y o := by
    intro yo
    obtain ⟨l,hl,nl,ml⟩ := id my
    exact nl (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl yo).mp ml)).2
  refine ⟨y,c,r,hy,my,yy,ce,(op_history w two hy ny dy yy ce).mpr ?_⟩
  intro t u v ht dt ty tt ue z hz zr zv
  exact first t u v ht dt ty tt ue z hz (cd_trans w zr rb) zv

#print axioms op_full_hits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
