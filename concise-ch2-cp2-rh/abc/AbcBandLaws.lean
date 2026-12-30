import AbcBandTest
import AbcBandFamily
import AbcBandLinear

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

/-- The mixed test gives an unconditional bound on its range.
    The last two equivalences leave the global estimate open. -/
def AbcBandLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b c n r m B H t x d, AbcPoint Q e o a b c n r → rc_count Q e o m →
    AbcFoldPrefix Q e o m B → AbcWindow Q e o H t → Within Q e o c H →
    rpow_at Q e o B t x → (¬ CountDvd Q e o c x) → (¬ CongruentCount Q e o c x e) →
    rc_count Q e o d → (∀ l, CountPrime Q e o l → CountDvd Q e o l c → Within Q e o d l) →
      AbcBandLower Q e o a b c r m d) ∧
  (∀ d k L, CountPrime Q e o d → rc_count Q e o k → (¬ SameRow Q k o) →
    rc_count Q e o L → AbcBandCase Q e o k L d) ∧
  (∀ a b c n r, AbcPoint Q e o a b c n r →
    ∃ x y z l s m, AbcPoint Q e o x y z l s ∧ AbcBand Q e o m z l ∧
      AbcBandFactors Q e o y m ∧ Within Q e o c z ∧ CountDvd Q e o n y) ∧
  (∀ m B c t a b u n, rc_count Q e o m → AbcFoldBase Q e o m B →
    AbcWindow Q e o c t → rc_count Q e o a → rc_count Q e o b →
    (¬ SameRow Q a o) → (¬ SameRow Q b o) → IntrinsicSum Q a b c →
    am_mul Q e o a b u → am_mul Q e o u c n →
    (AbcWindowHit Q e o t a b c B ↔
      ∃ r, AbcPoint Q e o a b c n r ∧ CountGCD Q e o B n r ∧
        (∀ g, CountGCD Q e o B n g → SameRow Q r g) ∧
        ∀ s, rc_count Q e o s → (AbcWindowHit Q e o t a b c s ↔ CountDvd Q e o r s))) ∧
  (∀ k, rc_count Q e o k →
    ∃ x y z l s m u, AbcPoint Q e o x y z l s ∧ SameRow Q x e ∧
      AbcBand Q e o m z l ∧ AbcBandFactors Q e o y m ∧
      am_mul Q e o k s u ∧ Smaller Q e o u z) ∧
  (AbcUniform Q e o ↔ AbcBandBound Q e o) ∧ (AbcUniform Q e o ↔ AbcBandTest Q e o)

theorem abc_band_laws (w : rw_marked Q e o f M D P) : AbcBandLaws Q e o := by
  obtain ⟨d,deg,hd,nd⟩ := abc_band_degree w
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ => abc_band_lower w,fun _ _ _ => abc_band_family w,
    fun _ _ _ _ _ => abc_band_send w deg hd nd,
    fun _ _ _ _ _ _ _ _ => abc_band_reading w,fun _ => abc_band_linear w,abc_band_bound w,abc_band_iff w⟩

#print axioms AbcBandLaws
#print axioms abc_band_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
