import AbcParcelEntries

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

variable {F H T X' Z : X}

/-- With t the number of distinct primes dividing s, the bound
    (F^t · d)^k < s holds for all sufficiently large s. -/
theorem abc_parcel_scaled (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s r t H q y, rc_count Q e o s → (¬ SameRow Q s o) → Smaller Q e o T s →
        AbcRadical Q e o s r → CountLength Q e o r t → rpow_at Q e o F t H →
        am_mul Q e o H d q → rpow_at Q e o q k y → Smaller Q e o y s := by
  obtain ⟨m,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have hm := count_add w hk hk kk
  obtain ⟨B,Fm,hB,nB,_⟩ := abc_power w hF nF hm
  obtain ⟨Z,dm,hZ,nZ,_⟩ := abc_power w hd nd hm
  obtain ⟨A,hA,nA,charge⟩ := abc_distinct_bound w hB
  obtain ⟨T,hT,AZ⟩ := cd_mul w hA hZ
  refine ⟨T,hT,aq_live w AZ nA nZ,?_⟩
  intro s r t H q y hs ns Ts rad len Ft Hd qk
  have hH := abc_power_count w hF Ft
  have nH := abc_power_live w hF nF Ft
  have ht := rpow_count Ft
  obtain ⟨X',Hm,_⟩ := abc_power w hH nH hm
  obtain ⟨R,Bt,_⟩ := abc_power w hB nB ht
  have BX := rpow_move w Bt am_refl am_refl (am_rev (abc_swap_indices w ht hm Ft Fm Hm Bt))
  obtain ⟨u,_,Ar⟩ := cd_mul w hA rad.1
  obtain ⟨v,_,As⟩ := cd_mul w hA hs
  have rs := divisor_within w rad.1 ns ((rad.2 s hs).mpr fun _ _ _ _ div => div)
  have Xv := within_trans w (charge s r t X' u hs ns rad len BX Ar)
    (abc_mul_mono w hA hs (abc_within_self w A) rs Ar As)
  exact abc_smooth_price w hk kk hH nH hd nd hs ns hA Hm dm As AZ Xv Ts Hd qk

/-- A fixed factor F for each distinct prime costs less than any
    fixed positive power of the support parameter, even after doubling. -/
theorem abc_parcel_price (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s r t H q y, rc_count Q e o s → (¬ SameRow Q s o) → Smaller Q e o T s →
        AbcRadical Q e o s r → CountLength Q e o r t → rpow_at Q e o F t H →
        am_mul Q e o H d q → rpow_at Q e o q k y → Smaller Q e o y s :=
  abc_parcel_scaled w (rc_succ (count_one w) two) (roc_live w (count_one w) two) hF nF hk

#print axioms abc_parcel_scaled
#print axioms abc_parcel_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
