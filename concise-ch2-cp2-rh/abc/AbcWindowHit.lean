import AbcWindowClock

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

variable {H J : X}

/-- Three zero readings and one unit reading. No radical, prime,
    list of divisors or coprimality predicate occurs in this test. -/
def AbcWindowHit (Q : X → X → Prop) (e o t a b c s : X) : Prop :=
  ∃ x u, rpow_at Q e o s t x ∧ rpow_at Q e o a t u ∧
    CongruentCount Q e o a x o ∧ CongruentCount Q e o b x o ∧
    CongruentCount Q e o c x o ∧ CongruentCount Q e o b u e

theorem abc_window_hit (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (sum : IntrinsicSum Q a b c)
    (cH : Within Q e o c H) (hs : rc_count Q e o s) :
    AbcWindowHit Q e o t a b c s ↔ ∃ n r, AbcPoint Q e o a b c n r ∧ CountDvd Q e o r s := by
  have aH := within_trans w (show Within Q e o a c from ⟨b,hb,sum⟩) cH
  have bH := within_trans w (show Within Q e o b c from ⟨a,ha,an_swap w sum⟩) cH
  have hc := count_add w ha hb sum
  have nc := abc_add_live w ha hb na sum
  constructor
  · rintro ⟨x,u,sx,au,xa,xb,xc,ub⟩
    have ba := (abc_window_one w clock hb nb bH ha na au).mp ub
    have cop : CountCoprime Q e o a b := fun i hi ia ib => ba i hi ib ia
    obtain ⟨j,hj,ab⟩ := cd_mul w ha hb
    obtain ⟨n,hn,jc⟩ := cd_mul w hj hc
    obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w jc (aq_live w ab na nb) nc)
    have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,cop,sum,⟨j,ab,jc⟩,rad⟩
    exact ⟨n,r,point,(abc_smooth_support w point hs).mpr
      ⟨(abc_window_smooth w clock ha na aH hs sx).mp xa,
       (abc_window_smooth w clock hb nb bH hs sx).mp xb,
       (abc_window_smooth w clock hc nc cH hs sx).mp xc⟩⟩
  rintro ⟨n,r,point,rs⟩
  obtain ⟨sa,sb,sc⟩ := (abc_smooth_support w point hs).mp rs
  obtain ⟨x,_,sx,_⟩ := rpow_total w (cd_axis w hs) clock.1
  obtain ⟨u,_,au,_⟩ := rpow_total w (cd_axis w ha) clock.1
  exact ⟨x,u,sx,au,(abc_window_smooth w clock ha na aH hs sx).mpr sa,
    (abc_window_smooth w clock hb nb bH hs sx).mpr sb,
    (abc_window_smooth w clock hc nc cH hs sx).mpr sc,
    (abc_window_one w clock hb nb bH ha na au).mpr
      (fun i hi ib ia => point.2.2.2.2.1 i hi ia ib)⟩

/-- Every valid endpoint above c gives the same answer, including
    when the exponent and all chosen representatives change. -/
theorem abc_window_stable (w : rw_marked Q e o f M D P)
    (first : AbcWindow Q e o H t) (last : AbcWindow Q e o J u)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (sum : IntrinsicSum Q a b c)
    (cH : Within Q e o c H) (cJ : Within Q e o c J) (hs : rc_count Q e o s) :
    AbcWindowHit Q e o t a b c s ↔ AbcWindowHit Q e o u a b c s :=
  (abc_window_hit w first ha hb na nb sum cH hs).trans
    (abc_window_hit w last ha hb na nb sum cJ hs).symm

/-- On a coprime sum the successful bases are exactly the multiples
    of the radical, which is itself a successful positive base. -/
theorem abc_window_first (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t)
    (point : AbcPoint Q e o a b c n r) (cH : Within Q e o c H) :
    AbcWindowHit Q e o t a b c r ∧
      ∀ s, rc_count Q e o s → (AbcWindowHit Q e o t a b c s ↔ CountDvd Q e o r s) := by
  have hit {s : X} (hs : rc_count Q e o s) := abc_window_hit w clock point.1 point.2.1
    point.2.2.1 point.2.2.2.1 point.2.2.2.2.2.1 cH hs
  have hr := point.2.2.2.2.2.2.2.1
  refine ⟨(hit hr).mpr ⟨n,r,point,cd_self w hr⟩,?_⟩
  intro s hs
  refine ⟨?_,fun rs => (hit hs).mpr ⟨n,r,point,rs⟩⟩
  intro pass
  obtain ⟨m,g,other,gs⟩ := (hit hs).mp pass
  exact cd_move w gs (abc_point_unique w other point am_refl am_refl).2.2 am_refl

#print axioms AbcWindowHit
#print axioms abc_window_hit
#print axioms abc_window_stable
#print axioms abc_window_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
