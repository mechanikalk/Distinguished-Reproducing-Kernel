import AbcParcelExample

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

/-- One explicit width for each support works at every height scale.
    The total number of possible final exponents counts each pair once.
    Eventual absence at a fixed exponent is a separate open question. -/
def AbcParcelLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ d a b g u F, AbcParcelBase Q e o d a b g u F ∧
    rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
    (∃ h j x c n, am_mul Q e o d d h ∧ IntrinsicSum Q h e j ∧ am_mul Q e o d h x ∧
      am_mul Q e o a a c ∧ AbcPoint Q e o e x c n b ∧
      AbcSmoothEntry Q e o b h j e x j ∧ AbcParcelLast Q e o b e x h ∧
      AbcParcelFront Q e o F b e x h) ∧
    (∀ s, rc_count Q e o s → (¬ SameRow Q s o) →
      ∃ r t H J v i, AbcParcelRead Q e o F s r t H J v i) ∧
    (∀ s r t H J v i G S R T L U V I, AbcParcelRead Q e o F s r t H J v i →
      AbcParcelRead Q e o G S R T L U V I → SameRow Q F G → SameRow Q s S →
      SameRow Q r R ∧ SameRow Q t T ∧ SameRow Q H L ∧ SameRow Q J U ∧
      SameRow Q v V ∧ SameRow Q i I) ∧
    (∀ s r t H, rc_count Q e o s → (¬ SameRow Q s o) →
      AbcRadical Q e o s r → CountLength Q e o r t → rpow_at Q e o F t H →
        (∀ Y Z, rc_count Q e o Y → (¬ SameRow Q Y o) → am_mul Q e o Y Y Z →
          AbcParcelTable Q e o s Y Z H ∧
          AbcAtMost Q e o H (fun x y j => AbcParcelSum Q e o s Y Z x y ∧ SameRow Q j e)) ∧
        AbcAtMost Q e o H (AbcParcelLast Q e o s) ∧
        (∀ N, am_mul Q e o H s N →
          ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
            AbcAtMost Q e o N (AbcSmoothEntry Q e o s k l) ∧
            AbcAtMost Q e o s (fun x y j => AbcSmoothEntry Q e o s k l x y j ∧
              ∃ z, am_mul Q e o H j z ∧ Within Q e o z s)) ∧
        (∀ J v k l, CountDivision Q e o H s J v → rc_count Q e o k →
          (¬ SameRow Q k o) → IntrinsicSum Q k e l →
          AbcAtMost Q e o s (fun x y j => AbcSmoothEntry Q e o s k l x y j ∧ Within Q e o j J))) ∧
    (∀ m l, rc_count Q e o m → IntrinsicSum Q m e l →
      ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
        ∀ s r t H J v, rc_count Q e o s → (¬ SameRow Q s o) → Smaller Q e o T s →
          AbcRadical Q e o s r → CountLength Q e o r t → rpow_at Q e o F t H →
          CountDivision Q e o H s J v →
          (¬ SameRow Q J o) ∧ ∀ x z, rpow_at Q e o s m x → rpow_at Q e o J l z →
            Smaller Q e o x z) ∧
    (∀ s x y k, rc_count Q e o s → (¬ SameRow Q s o) → AbcParcelLast Q e o s x y k →
      ∃ c n r l m A B C D', AbcPoint Q e o x y c n r ∧ CountDvd Q e o r s ∧
        Smaller Q e o s c ∧ IntrinsicSum Q k e l ∧ IntrinsicSum Q l e m ∧
        rpow_at Q e o c k A ∧ rpow_at Q e o s l B ∧ Within Q e o A B ∧
        rpow_at Q e o c l C ∧ rpow_at Q e o s m D' ∧ Smaller Q e o D' C) ∧
    (∀ s x y k X' Y i, rc_count Q e o s → (¬ SameRow Q s o) →
      AbcParcelLast Q e o s x y k → AbcParcelLast Q e o s X' Y i →
      SameRow Q x X' → SameRow Q y Y → SameRow Q k i) ∧
    (∀ k, rc_count Q e o k →
      ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
        ∀ s x y, rc_count Q e o s → Smaller Q e o T s →
          AbcParcelFront Q e o F s x y k → AbcParcelLast Q e o s x y k) ∧
    (AbcUniform Q e o ↔ AbcParcelAbsent Q e o F)

theorem abc_parcel_laws (w : rw_marked Q e o f M D P) : AbcParcelLaws Q e o := by
  obtain ⟨d,a,b,g,u,F,base,hF,nF⟩ := abc_parcel_base w
  refine ⟨d,a,b,g,u,F,base,hF,nF,abc_parcel_example w base hF nF,
    fun _ => abc_parcel_read w hF nF,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => abc_parcel_unique_read w hF,?_,
    fun _ _ => abc_parcel_limit w base.1 hF nF,
    fun _ _ _ _ => abc_parcel_last w,fun _ _ _ _ _ _ _ => abc_parcel_unique w,
    fun _ => abc_parcel_eventual w base.1 hF nF,abc_parcel_iff w base hF nF⟩
  intro s r t H hs ns rad len Ft
  have hH := abc_power_count w hF Ft
  obtain ⟨z,_,ss⟩ := cd_mul w hs hs
  have table := abc_parcel_band w base hs ns rad len Ft hs ns ss
  refine ⟨?_,abc_parcel_total w hs ns ss hH table,
    fun _ Hs => abc_parcel_entries w hs ns ss hH Hs table,
    fun _ _ _ _ => abc_parcel_small w hs ns ss hH table⟩
  intro Y Z hY nY YY
  have band := abc_parcel_band w base hs ns rad len Ft hY nY YY
  exact ⟨band,abc_parcel_pairs w hH band⟩

#print axioms AbcParcelLaws
#print axioms abc_parcel_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
