import AbcTail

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

/-- Remove one occurrence of every prime simultaneously. The remaining
    count is forced and supported only on primes that occurred before. -/
theorem abc_repeat (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r) :
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ am_mul Q e o r u n ∧
      (∀ v, am_mul Q e o r v n → SameRow Q u v) ∧
      ∀ p i j, CountPrime Q e o p → CountMultiplicity Q e o p n i →
        CountMultiplicity Q e o p u j →
        (CountDvd Q e o p n → IntrinsicSum Q j e i) ∧
        ((¬ CountDvd Q e o p n) → SameRow Q j o ∧ SameRow Q i o) := by
  have hr := (abc_radical_iff w hn nn).mp rad
  obtain ⟨u,hu,ru⟩ := (rad.2 n hn).mpr (fun _ _ _ _ pn => pn)
  refine ⟨u,hu,fun uo => nn ((am_zero w ru).mpr (.inr uo)),ru,
    fun _ rv => (am_cancel w hr.2.1 ru rv).mpr am_refl,?_⟩
  intro p i j hp ti tj
  constructor
  · intro pn
    obtain ⟨m,je⟩ := (an_group w).reversible.toProbeSum.total j e
    have tm := tally_product w ((hr.2.2 p hp).1 pn) tj ru (an_swap w je)
    exact (ag_rows w am_refl am_refl (tally_unique w (hit_weight w p) tm ti)).mp je
  intro no
  have un : CountDvd Q e o u n := ⟨r,hr.1,aq_comm w ru (cd_axis w hu)⟩
  exact ⟨(hs_row_cases w j o).resolve_right
    (fun nj => no (cd_trans w ((multiplicity_support w hp tj).mpr nj) un)),
    (hs_row_cases w i o).resolve_right (fun ni => no ((multiplicity_support w hp ti).mpr ni))⟩

theorem abc_dilate (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b) :
    Smaller Q e o x y ↔ Smaller Q e o a b := by
  refine ⟨?_,smaller_cancel w hx hy hd dx dy⟩
  rintro ⟨m,hm,nm,xm⟩
  obtain ⟨l,hl,dm⟩ := cd_mul w hd hm
  exact ⟨l,hl,aq_live w dm nd nm,ag_distrib w xm dx dm dy⟩

/-- Multiplying the original comparison by (ab)^k gives the same
    endpoints as multiplying the repeat comparison by r^k.
    Both multipliers are positive, even if one summand is the unit. -/
theorem abc_repeat_test (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n)
    (hu : rc_count Q e o u) (ru : am_mul Q e o r u n)
    (kl : IntrinsicSum Q k e l) (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (tk : rpow_at Q e o t k v) (uk : rpow_at Q e o u k s)
    (rv : am_mul Q e o r v z) :
    Smaller Q e o y x ↔ Smaller Q e o z s := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have ht := count_mul w point.1 point.2.1 ab
  have nt := aq_live w ab point.2.2.1 point.2.2.2.1
  have hv := abc_power_count w ht tk
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have hs := abc_power_count w hu uk
  have hz := count_mul w hr hv rv
  obtain ⟨i,rk,hi,ni,_⟩ := abc_power w hr nr (rpow_count ck)
  obtain ⟨j,_,vx⟩ := cd_mul w hv hx
  obtain ⟨m,_,vy⟩ := cd_mul w hv hy
  have is' := (rpow_product w ru rk uk).mp ((rpow_product w tc tk ck).mpr vx)
  have ri := (rpow_step w rk kl).mp rl
  have iz := aq_comm w (am_compose w (aq_comm w rv (cd_axis w hv)) ri vy) (cd_axis w hi)
  exact (abc_dilate w hy hx hv (abc_power_live w ht nt tk) vy vx).trans
    (abc_dilate w hz hs hi ni iz is').symm

/-- Bound the exceptional heights using the repeated factors u.
    The two powers have the same exponent. -/
def AbcRepeatTail (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c n r t u v s z, AbcPoint Q e o a b c n r → am_mul Q e o a b t →
        am_mul Q e o t c n → rc_count Q e o u → am_mul Q e o r u n →
        rpow_at Q e o t k v → rpow_at Q e o u k s → am_mul Q e o r v z →
        Smaller Q e o z s → Within Q e o c h

theorem abc_repeat_tail_iff (w : rw_marked Q e o f M D P) :
    AbcTail Q e o ↔ AbcRepeatTail Q e o := by
  constructor
  · intro tail k hk nk
    obtain ⟨h,hh,nh,all⟩ := tail k hk nk
    refine ⟨h,hh,nh,?_⟩
    intro a b c n r t u v s z point ab tc hu ru tk uk rv zs
    obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
    obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
    obtain ⟨x,ck,_⟩ := abc_power w hc nc hk
    obtain ⟨y,rl,_⟩ := abc_power w hr nr (rc_succ hk kl)
    exact all a b c n r l x y point kl ck rl
      ((abc_repeat_test w point ab tc hu ru kl ck rl tk uk rv).mpr zs)
  intro tail k hk nk
  obtain ⟨h,hh,nh,all⟩ := tail k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨_,_,hn,nn,hr,_⟩ := abc_positive w point
  have keep := point
  obtain ⟨ha,hb,na,nb,_,_,⟨t,ab,tc⟩,rad⟩ := point
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn rad
  obtain ⟨v,tk,hv,_⟩ := abc_power w (count_mul w ha hb ab) (aq_live w ab na nb) hk
  obtain ⟨s,uk,_⟩ := abc_power w hu nu hk
  obtain ⟨z,_,rv⟩ := cd_mul w hr hv
  exact all a b c n r t u v s z keep
    ab tc hu ru tk uk rv
    ((abc_repeat_test w keep
      ab tc hu ru kl ck rl tk uk rv).mp yx)

#print axioms abc_repeat
#print axioms abc_dilate
#print axioms abc_repeat_test
#print axioms AbcRepeatTail
#print axioms abc_repeat_tail_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
