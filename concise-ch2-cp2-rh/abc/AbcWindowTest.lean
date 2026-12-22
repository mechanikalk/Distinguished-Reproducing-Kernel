import AbcWindowHit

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

variable {H : X}

/-- No fixed ratio can replace the power comparison. Each example
    survives every choice of cutoff and simultaneous return above c. -/
theorem abc_window_linear (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b c s z, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧
      rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o k s z ∧ Smaller Q e o z c ∧
      ∀ H t, Within Q e o c H → AbcWindow Q e o H t → AbcWindowHit Q e o t e b c s := by
  obtain ⟨b,c,n,s,z,point,ks,big⟩ := abc_linear_fails w hk
  obtain ⟨_,_,_,_,hs,ns,_⟩ := abc_positive w point
  exact ⟨b,c,s,z,point.2.1,point.2.2.2.1,point.2.2.2.2.2.1,hs,ns,ks,big,
    fun _ _ cH clock => (abc_window_first w clock point cH).1⟩

/-- Can a base below the power threshold give all four readings
    for a sufficiently high sum? -/
def AbcWindowTest (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ H t a b c s l x y, AbcWindow Q e o H t →
        rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
        IntrinsicSum Q a b c → Within Q e o c H → Smaller Q e o h c →
        rc_count Q e o s → (¬ SameRow Q s o) → IntrinsicSum Q k e l →
        rpow_at Q e o c k x → rpow_at Q e o s l y → Smaller Q e o y x →
        ¬ AbcWindowHit Q e o t a b c s

theorem abc_window_forward (w : rw_marked Q e o f M D P)
    (tail : AbcTail Q e o) : AbcWindowTest Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,limit⟩ := tail k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro H t a b c s l x y clock ha hb na nb sum cH high hs ns kl ck sl yx hit
  obtain ⟨n,r,point,rs⟩ := (abc_window_hit w clock ha hb na nb sum cH hs).mp hit
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨z,rl,hz,_⟩ := abc_power w hr nr (rpow_count sl)
  have zy := abc_power_mono w hr hs (divisor_within w hr ns rs) rl sl
  have zx := abc_smooth_above w hz (abc_power_count w (abc_positive w point).1 ck) zy yx
  exact read_no_back w high (limit a b c n r l x z point kl ck rl zx)

theorem abc_window_back (w : rw_marked Q e o f M D P)
    (test : AbcWindowTest Q e o) : AbcTail Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,exclude⟩ := test k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨t,clock⟩ := abc_window_clock w hc
  have cc := abc_within_self w c
  exact (abc_order w hc hh).resolve_right fun high =>
    exclude c t a b c r l x y clock point.1 point.2.1 point.2.2.1 point.2.2.2.1
      point.2.2.2.2.2.1 cc high hr nr kl ck rl yx (abc_window_first w clock point cc).1

theorem abc_window_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcWindowTest Q e o :=
  (abc_tail_iff w).trans ⟨abc_window_forward w,abc_window_back w⟩

#print axioms abc_window_linear
#print axioms AbcWindowTest
#print axioms abc_window_forward
#print axioms abc_window_back
#print axioms abc_window_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
