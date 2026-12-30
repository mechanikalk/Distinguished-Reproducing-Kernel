import BPoPositive
import BPoRough

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Select indices d times odd counts. Read their total at
    d(m+1)-1 and remove its two exact factors G(d) and d. -/
def BPoWindow (Q : X → X → Prop) (e o n : X) (G : X → X → Prop) (d l m : X) : Prop :=
  ∃ t a r u N v z b, am_mul Q e o d n t ∧ G d a ∧ rc_count Q e o a ∧
    ¬ SameRow Q a o ∧ rc_count Q e o r ∧ IntrinsicSum Q r e d ∧
    am_mul Q e o d m u ∧ IntrinsicSum Q u r N ∧
    BOTotal Q e o (BSlSlice Q e o d t G) N v ∧
    am_mul Q e o a z v ∧ am_mul Q e o d b z ∧
    ∀ y s, am_mul Q e o l b y → am_mul Q e o m m s → Box Q e o y s

theorem bpo_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o)
    (pow : rpow_at Q e o n k d) (hm : rc_count Q e o m) :
    BGrTest Q e o (BSlSlice Q e o e n G) l m ↔ BPoWindow Q e o n G d l m := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have zero : rc_count Q e o o := rc_null am_refl
  have cut : ∀ t, am_mul Q e o d n t → ∃ b, BOTotal Q e o (BSpRough Q e o t G) m b :=
    fun _ dt => bo_exists w (bo_sum_data w (bsp_rough_data w data
      (count_mul w hd prime.1 dt) (aq_live w dt nd prime.2.1))) zero hm
  constructor
  · intro test
    obtain ⟨t,ht,dn⟩ := cd_mul w hd prime.1
    have nt := aq_live w dn nd prime.2.1
    obtain ⟨a,da⟩ := data.1 d hd nd
    obtain ⟨ha,na⟩ := bpo_positive w hA hB mask two prime path ni pow da
    obtain ⟨r,hr,re⟩ := (rc_cases hd).resolve_left nd
    obtain ⟨u,hu,dm⟩ := cd_mul w hd hm
    obtain ⟨N,ur⟩ := (an_group w).reversible.toProbeSum.total u r
    obtain ⟨v,hit⟩ := bo_exists w (bo_sum_data w (bsl_data w data hd nd ht nt)) zero
      (count_add w hu hr ur)
    obtain ⟨b,read⟩ := cut t dn
    obtain ⟨z,db,az⟩ := bsl_read w data one fac hd nd ht nt ⟨n,prime.1,dn⟩
      da hm hr re dm ur read hit
    obtain ⟨p,orig⟩ := bo_exists w (bo_sum_data w (bsl_data w data
      (count_one w) (am_one_live w) prime.1 prime.2.1)) zero hm
    have pb := bpo_rough w data prime pow dn orig read
    exact ⟨t,a,r,u,N,v,z,b,dn,da,ha,na,hr,re,dm,ur,hit,az,db,fun y s lb mm =>
      test p y s orig (am_move w lb am_refl (am_rev pb) am_refl) mm⟩
  rintro ⟨t,a,r,u,N,v,z,b,dn,da,_,na,hr,re,dm,ur,hit,az,db,ok⟩ p y s orig lp mm
  obtain ⟨q,read⟩ := cut t dn
  obtain ⟨Z,dq,aZ⟩ := bsl_read w data one fac hd nd (count_mul w hd prime.1 dn)
    (aq_live w dn nd prime.2.1) ⟨n,prime.1,dn⟩ da hm hr re dm ur read hit
  have qb := (am_cancel w nd dq db).mpr ((am_cancel w na aZ az).mpr am_refl)
  have pb := am_trans (bpo_rough w data prime pow dn orig read) qb
  exact ok y s (am_move w lp am_refl pb am_refl) mm

#print axioms BPoWindow
#print axioms bpo_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
