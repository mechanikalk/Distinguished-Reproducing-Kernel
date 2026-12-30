import AbcLiftRecord
import AbcLiftReturn
import AbcLiftExample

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

/-- Measure each odd degree, exhibit a repeated new prime, and give
    a single coefficient across the indicated range of degrees. -/
def AbcLiftLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ h l F b j v W, AbcParcelBase Q e o h l b j v W ∧ am_mul Q e o h h F ∧
    AbcLiftExample Q e o h l F ∧
    (∀ a b c n r i t d x y z m s q R u g A B v V,
      AbcPoint Q e o a b c n r → rc_count Q e o i → IntrinsicSum Q i i t → IntrinsicSum Q t e d →
      AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V →
      AbcLiftRecord Q e o h l c r d s q u g) ∧
    (∀ k N, rc_count Q e o k → rc_count Q e o N → (¬ SameRow Q N o) →
      ∃ L j H I O, IntrinsicSum Q k e L ∧ am_mul Q e o F L j ∧
        rpow_at Q e o j L H ∧ rpow_at Q e o N L I ∧ am_mul Q e o H I O ∧
        rc_count Q e o O ∧ (¬ SameRow Q O o) ∧ AbcLiftBound Q e o k L N O ∧
      ∀ a b c n r t d x y z m s q R u g A B v V E T, AbcPoint Q e o a b c n r →
        rc_count Q e o t → IntrinsicSum Q t e d →
        AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V →
        Within Q e o L d → AbcLiftExcess Q e o g d E → am_mul Q e o N r T → Within Q e o E T →
        AbcEstimate Q e o z s k O) ∧
    (∀ Y x y k z m s, rc_count Q e o Y → (¬ SameRow Q Y o) →
      AbcParcelFront Q e o W Y x y k → AbcPoint Q e o x y z m s → AbcLiftLimit Q e o W Y k z s) ∧
    (∀ k l H, rc_count Q e o k → IntrinsicSum Q k e l → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
        ∀ Y x y z m s, rc_count Q e o Y → Smaller Q e o T Y →
          AbcParcelFront Q e o W Y x y k → AbcPoint Q e o x y z m s →
          ¬ AbcEstimate Q e o z s l H) ∧
    (∀ k N, rc_count Q e o k → rc_count Q e o N → (¬ SameRow Q N o) →
      ∃ l L T, IntrinsicSum Q k e l ∧ IntrinsicSum Q l e L ∧ rc_count Q e o T ∧
        (¬ SameRow Q T o) ∧ ∀ Y x y, rc_count Q e o Y → Smaller Q e o T Y →
          AbcParcelFront Q e o W Y x y k → AbcLiftObstruction Q e o L N x y) ∧
    (AbcUniform Q e o ↔ AbcLiftRemaining Q e o W)

theorem abc_lift_laws (w : rw_marked Q e o f M D P) : AbcLiftLaws Q e o := by
  obtain ⟨h,l,b,j,v,W,base,hW,nW⟩ := abc_parcel_base w
  have two := base.1
  have three := base.2.1
  have hh := rc_succ (count_one w) two
  obtain ⟨F,_,four⟩ := cd_mul w hh hh
  refine ⟨h,l,F,b,j,v,W,base,four,abc_lift_example w two three four,?_,?_,
    fun _ _ _ _ _ _ _ => abc_lift_stop w hW nW,fun _ _ _ => abc_lift_index w hW nW,
    fun _ _ => abc_lift_front w two four hW nW,abc_lift_iff w base four hW nW⟩
  · intro a b c n r i t d x y z m s q R u g A B v V point hi ii td data
    exact abc_lift_record w two three point hi ii td data
  intro k N hk hN nN
  obtain ⟨L,kL⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨J,H,I,O,fJ,jH,NI,HI,hO,nO,bound⟩ := abc_lift_uniform w two four hk kL hN nN
  refine ⟨L,J,H,I,O,kL,fJ,jH,NI,HI,hO,nO,bound,?_⟩
  intro a b c n r t d x y z m s q R u g A B v V E T point ht td data Ld ex Nr ET
  exact abc_lift_allow w hN bound point ht td data Ld ex Nr ET

#print axioms AbcLiftLaws
#print axioms abc_lift_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
