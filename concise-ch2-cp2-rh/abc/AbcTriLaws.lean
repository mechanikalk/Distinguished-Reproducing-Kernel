import AbcTriReturn
import AbcTriShort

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

/-- The uniform assertion is equivalent to each of the last two
    tests. The finite construction permits a larger input. -/
def AbcTriLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ K s, AbcTriHeight Q e o K s →
    rc_count Q e o K ∧ (¬ SameRow Q K o) ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
    TurnRoot Q e o K) ∧
  (∀ k K, rc_count Q e o k → rc_count Q e o K →
    AbcTriPick Q e o k K ∨ ¬ AbcTriPick Q e o k K) ∧
  (∀ k t A, rc_count Q e o k → rc_count Q e o t → (¬ SameRow Q t o) →
    rc_count Q e o A → (¬ SameRow Q A o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ V, AbcTriScale Q e o k t A Y V ∧ AbcTriReturn Q e o k Y V) ∧
  (∀ z K x a n, rc_count Q e o z → Smaller Q e o e z → am_mul Q e o z z K →
    rc_count Q e o x → am_mul Q e o x x a → IntrinsicSum Q a e n →
    CountDvd Q e o K n → Smaller Q e o z x) ∧
  (∀ h, rc_count Q e o h →
    ∃ k K, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Smaller Q e o h K ∧ AbcTriPick Q e o k K) ∧
  (AbcUniform Q e o ↔ AbcTriCommon Q e o) ∧
  (AbcUniform Q e o ↔ AbcTriShort Q e o)

theorem abc_tri_laws (w : rw_marked Q e o f M D P) : AbcTriLaws Q e o := by
  refine ⟨fun _ _ => abc_tri_data w,fun _ _ => abc_tri_decide w,?_,
    fun _ _ _ _ _ => abc_tri_beyond w,fun _ => abc_tri_escape w,abc_tri_common w,abc_tri_short w⟩
  intro k t A hk ht nt hA nA
  obtain ⟨Z,hZ,nZ,all⟩ := abc_tri_cube w hk ht nt hA nA
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨V,scale⟩ := all Y hY ZY
  have he := count_one w
  have nY := abc_digits_base_live w (abc_smooth_above w he hY
    (divisor_within w he nZ ⟨Z,hZ,am_one_left⟩) ZY)
  obtain ⟨b,YA,hb,nb,_⟩ := abc_power w hY nY hA
  have few := scale.2.2.2.2 e b he (am_one_live w) YA (divisor_within w he nb ⟨b,hb,am_one_left⟩)
  exact ⟨V,scale,abc_tri_return w hk hY nY scale.1 few⟩

#print axioms AbcTriLaws
#print axioms abc_tri_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
