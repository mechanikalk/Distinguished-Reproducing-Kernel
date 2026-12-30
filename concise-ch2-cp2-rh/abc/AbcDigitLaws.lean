import AbcCompress
import AbcDigitLaw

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

/-- Counts and positions refer to the recovered axis. The two
    uniform height questions occur only as members of an equivalence. -/
def AbcDigitLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ d c, rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o c →
    Smaller Q e o e c → ∃ b, AbcRadix Q e o d c b ∧
      (∀ s, AbcRadix Q e o d c s → SameRow Q b s) ∧
      ∀ s v, rc_count Q e o s → rpow_at Q e o s d v → (Within Q e o b s ↔ Within Q e o c v)) ∧
  (∀ d, rc_count Q e o d → (¬ SameRow Q d o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ c, rc_count Q e o c → Smaller Q e o h c → ∃ b, AbcScale Q e o d c b) ∧
  (∀ b g, rc_count Q e o b → Smaller Q e o e b → rc_count Q e o g → (¬ SameRow Q g o) →
    (∃ h, AbcDigits Q e o b g h ∧
      ∀ x y, AbcDigits Q e o b x y → SameRow Q g x → SameRow Q h y) ∧
    ∀ h u v, rpow_at Q e o b h u → am_mul Q e o b u v →
      (AbcDigits Q e o b g h ↔ Within Q e o u g ∧ Smaller Q e o g v)) ∧
  (∀ b l n s, rc_count Q e o b → Smaller Q e o e b →
    (AbcGroups Q e o l n s ↔ ∃ u v, AbcLayout Q e o b l n s u v)) ∧
  (∀ b l n s u v, rc_count Q e o b → Smaller Q e o e b → AbcLayout Q e o b l n s u v →
    AbcFloorPower Q e o b n u ∧ AbcDigitProduct Q e o b s v l) ∧
  (∀ m, rc_count Q e o m → (¬ SameRow Q m o) →
    ∃ k h, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c l s x y, rc_count Q e o a → rc_count Q e o b →
        IntrinsicSum Q a b c → IntrinsicSum Q m e l → AbcFactorTriple Q e o l a b c s →
        rpow_at Q e o c m x → rpow_at Q e o s l y → Smaller Q e o y x →
        Smaller Q e o h c → AbcShort Q e o k a b c) ∧
  (∀ a b c n r k d x y, AbcPoint Q e o a b c n r → AbcShort Q e o k a b c →
    IntrinsicSum Q k e d → rpow_at Q e o c k x → rpow_at Q e o r d y → Smaller Q e o y x) ∧
  (AbcUniform Q e o ↔ AbcDigitBound Q e o)

theorem abc_digit_laws (w : rw_marked Q e o f M D P) : AbcDigitLaws Q e o := by
  refine ⟨?_,fun _ => abc_scale w,?_,?_,fun _ _ _ _ _ _ => abc_layout_bounds w,
    fun _ => abc_compress w,fun _ _ _ _ _ _ _ _ _ => abc_short_exception w,abc_digits_iff_uniform w⟩
  · intro d c hd nd hc ec
    obtain ⟨b,base⟩ := abc_radix_exists w hd nd hc ec
    exact ⟨b,base,fun _ => abc_radix_unique w base,fun _ _ => abc_radix_iff w base⟩
  · intro b g hb eb hg ng
    obtain ⟨h,dig⟩ := abc_digits_exists w hb eb hg ng
    exact ⟨⟨h,dig,fun _ _ => abc_digits_unique w hb eb dig⟩,
      fun _ _ _ => abc_digits_iff w hb eb hg ng⟩
  intro b l n s hb eb
  exact ⟨abc_layout_exists w hb eb,fun ⟨_,_,lay⟩ => abc_layout_groups lay⟩

#print axioms AbcDigitLaws
#print axioms abc_digit_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
