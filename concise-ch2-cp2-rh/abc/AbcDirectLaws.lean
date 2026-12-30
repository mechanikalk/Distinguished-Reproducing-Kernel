import AbcDirectAll
import AbcDirectRange
import AbcDirectExample
import AbcDirectWitness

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

/-- Unconditional measurements, witnesses and restricted estimates.
    Each last comparison is an equivalence with the open assertion. -/
def AbcDirectLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a b c n r d, AbcPoint Q e o a b c n r → rc_count Q e o d → (¬ SameRow Q d o) →
    ∃ x y z m s q U, AbcDirectData Q e o a b c d x y z m s q U ∧
      (¬ SameRow Q U o) ∧ CountDvd Q e o U q ∧
      (∃ R, am_mul Q e o r q R ∧ am_mul Q e o s U R) ∧
      (∀ i j k t h g V, AbcDirectData Q e o a b c d i j k t h g V →
        SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z k ∧ SameRow Q m t ∧
        SameRow Q s h ∧ SameRow Q q g ∧ SameRow Q U V) ∧
      (∀ V W R S, am_mul Q e o c U V → am_mul Q e o s V W →
        am_mul Q e o r z R → am_mul Q e o d R S → Within Q e o R W ∧ Within Q e o W S) ∧
      ∀ l i j k t h g V, (¬ SameRow Q l o) →
        AbcDirectData Q e o a b c l i j k t h g V → CountDvd Q e o d l → CountDvd Q e o U V) ∧
  (∀ a b c n r d x y z m s q U, AbcPoint Q e o a b c n r → CountPrime Q e o d →
    (¬ CountDvd Q e o d b) → AbcDirectData Q e o a b c d x y z m s q U →
    CountCoprime Q e o n q ∧
    (∃ B, AbcRadical Q e o q B ∧ am_mul Q e o r B s ∧ am_mul Q e o B U q) ∧
    AbcFoldReading Q e o a c n x z U ∧
    (∀ T, AbcFoldReading Q e o a c n x z T → SameRow Q U T) ∧
    ∀ i, rc_count Q e o i → CountDvd Q e o i q → CongruentCount Q e o d i e) ∧
  (∀ a b c n r H, AbcPoint Q e o a b c n r → rc_count Q e o H →
    ∃ T, AbcDirectProbe Q e o a b c n H T ∧ AbcDirectUnion Q e o a b c H T ∧
      (∀ U, AbcDirectProbe Q e o a b c n H U → SameRow Q T U) ∧
      (∀ U, AbcDirectUnion Q e o a b c H U → SameRow Q T U) ∧
      (∀ p j A, CountPrime Q e o p → (¬ SameRow Q j o) → rpow_at Q e o p j A →
        (CountDvd Q e o A T ↔ AbcDirectHit Q e o a b c H A)) ∧
      ∀ d x y z m s q U, (¬ SameRow Q d o) →
        AbcDirectData Q e o a b c d x y z m s q U →
        (∀ i, CountPrime Q e o i → (¬ CountDvd Q e o i b) →
          Within Q e o i H → CountDvd Q e o i d) → CountDvd Q e o T U) ∧
  (∀ k N, rc_count Q e o k → rc_count Q e o N → (¬ SameRow Q N o) →
    ∃ l I, IntrinsicSum Q k e l ∧ rpow_at Q e o N l I ∧ rc_count Q e o I ∧
      (¬ SameRow Q I o) ∧ ∀ a b c n r d x y z m s q U T,
        AbcPoint Q e o a b c n r → (¬ SameRow Q d o) →
        AbcDirectData Q e o a b c d x y z m s q U → Within Q e o l d →
        am_mul Q e o N r T → Within Q e o U T → AbcEstimate Q e o z s k I) ∧
  (∀ H, rc_count Q e o H →
    ∃ d p b c n r x y z m s q U, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e p ∧
      CountPrime Q e o d ∧ (¬ CountDvd Q e o d b) ∧ AbcPoint Q e o e b c n r ∧
      AbcDirectData Q e o e b c d x y z m s q U ∧ IntrinsicSum Q e c q ∧
      am_mul Q e o p U q ∧ rpow_at Q e o p H U ∧ Smaller Q e o H U) ∧
  (∀ H, rc_count Q e o H → (AbcUniform Q e o ↔ AbcDirectTest Q e o H)) ∧
  ∃ d, IntrinsicSum Q e e d ∧ ∀ H, rc_count Q e o H → Within Q e o d H →
    (∀ N, rc_count Q e o N →
      ∃ a b c n r q U V B W, AbcDirectCase Q e o d H N a b c n r e q U V B W) ∧
    (AbcUniform Q e o ↔ AbcDirectRare Q e o d H)

theorem abc_direct_laws (w : rw_marked Q e o f M D P) : AbcDirectLaws Q e o := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨fun _ _ _ _ _ _ => abc_direct_all w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => abc_direct_reading w,
    fun _ _ _ _ _ _ => abc_direct_identify w,
    fun _ _ => abc_direct_range w,
    fun _ => abc_direct_example w,
    fun _ => abc_direct_iff w,d,two,?_⟩
  intro H hH dH
  exact ⟨fun _ => abc_direct_witness_high w two hH dH,abc_direct_restricted w two hH dH⟩

#print axioms AbcDirectLaws
#print axioms abc_direct_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
