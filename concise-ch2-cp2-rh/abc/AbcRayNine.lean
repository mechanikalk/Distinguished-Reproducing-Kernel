import AbcRayTest
import AbcRayBirth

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

variable {V Y : X}

/-- Up to V itself the only divisor of a first input supported on
    primes congruent to one modulo V is the unit. -/
theorem abc_ray_prefix (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j)
    (hV : rc_count Q e o V) (hY : rc_count Q e o Y) (YV : Within Q e o Y V)
    (first : AbcFirstInput Q e o j Y x) (hb : rc_count Q e o b) (bx : CountDvd Q e o b x)
    (good : ∀ p, CountPrime Q e o p → CountDvd Q e o p b → CongruentCount Q e o V p e) :
    SameRow Q b e := by
  have nb : ¬ SameRow Q b o := by
    obtain ⟨_,_,mul⟩ := bx
    exact fun bo => first.2.1 ((am_zero w mul).mpr (.inl bo))
  refine (hs_row_cases w b e).resolve_right ?_
  intro ne
  obtain ⟨p,hp,pb⟩ := count_prime_factor w hb nb ne
  obtain ⟨c,_,cY,pick,pc⟩ := (abc_ray_support w hj hY first hp).mp (cd_trans w pb bx)
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp pick
  have pY := within_trans w (divisor_within w hp.1 (abc_positive w point).2.1 pc) cY
  exact read_no_back w (abc_ray_above w hV hp (good p hp pb)) (within_trans w pY YV)

/-- From nine, every permitted V eventually occurs at a high enough
    index. The threshold of a polynomial estimate must allow this
    change beyond V. Here j and V vary together. -/
def AbcRayNine (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ E, rc_count Q e o E →
    ∃ d K, IntrinsicSum Q e e d ∧ rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
      ∀ V j, rc_count Q e o j → AbcRayScale Q e o d K V j →
        ∃ Y x b L p, rc_count Q e o Y ∧ Smaller Q e o V Y ∧ AbcFirstInput Q e o j Y x ∧
          rc_count Q e o b ∧ CountDvd Q e o b x ∧ rpow_at Q e o Y E L ∧ Smaller Q e o L b ∧
          (∀ a, rc_count Q e o a → CountDvd Q e o a b → CongruentCount Q e o V a e) ∧
          CountPrime Q e o p ∧ CountDvd Q e o p b ∧ Smaller Q e o V p ∧ AbcRayBirth Q e o j Y p

theorem abc_ray_nine (w : rw_marked Q e o f M D P) : AbcRayNine Q e o := by
  intro E hE
  obtain ⟨d,t,h,k,c,two,_,four,five,_,nine⟩ := abc_column_seed w
  have hd := rc_succ (count_one w) two
  have hh := count_mul w hd hd four
  obtain ⟨_,_,_,_,_,_,_,_,_,_,force⟩ := abc_ray_force w d E two hE
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k (rc_succ hh five) (roc_live w hh five)
  refine ⟨d,K,two,hK,nK,?_⟩
  intro V j hj scale
  obtain ⟨Y,L,b,hY,cY,YL,hb,nb,Lb,good,all⟩ := send V j hj scale c nine
  obtain ⟨_,_,_,_,_,dt,dp,dq,_⟩ := scale
  have hV := count_mul w hd (count_mul w hd (abc_power_count w hd dt) dp) dq
  obtain ⟨x,first⟩ := abc_first_exists w hj hY
  have bx := all x first.1 ((first.2.2 x first.1).mpr (cd_self w first.1))
  obtain ⟨_,_,_,_,_,_,_,pt,_⟩ := (abc_common_height w).mp nine
  have nY : ¬ SameRow Q Y o := by
    obtain ⟨i,hi,ci⟩ := cY
    exact fun yo => (abc_positive w pt).2.1 (ro_proper w (roc_nonnegative w (abc_positive w pt).1)
      (roc_nonnegative w hi) ((ag_rows w am_refl am_refl yo).mp ci)).1
  have ne : ¬ SameRow Q b e := by
    intro be
    have bL : am_mul Q e o b L L := am_move w am_one_left (am_rev be) am_refl am_refl
    exact read_no_back w Lb (divisor_within w hb (abc_power_live w hY nY YL)
      ⟨L,abc_power_count w hY YL,bL⟩)
  have VY := (abc_order w hY hV).resolve_left (fun YV =>
    ne (abc_ray_prefix w hj hV hY YV first hb bx (fun p hp => good p hp.1)))
  obtain ⟨p,hp,pb⟩ := count_prime_factor w hb nb ne
  exact ⟨Y,x,b,L,p,hY,VY,first,hb,bx,YL,Lb,good,hp,pb,abc_ray_above w hV hp (good p hp.1 pb),
    abc_ray_birth w hj hY first hp (cd_trans w pb bx)⟩

#print axioms abc_ray_prefix
#print axioms AbcRayNine
#print axioms abc_ray_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
