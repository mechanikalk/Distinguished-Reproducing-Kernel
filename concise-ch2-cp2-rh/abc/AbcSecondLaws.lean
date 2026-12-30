import AbcOutside
import AbcPairResidual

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

/-- Both outcomes of the second application, the explicit bound on
    one of them, and the remaining uniform question. -/
def AbcSecondLaws (Q : X → X → Prop) (e o : X) : Prop :=
  AbcPairUniform Q e o ∧ AbcPairResidualBound Q e o ∧ (AbcUniform Q e o ↔ AbcOutsideBound Q e o) ∧
  (∀ k, rc_count Q e o k →
    ∃ b c n r v, AbcPoint Q e o e b c n r ∧ Smaller Q e o k c ∧ am_mul Q e o r r v ∧
      ∀ A B C, AbcImage Q e o e A → AbcImage Q e o b B → AbcImage Q e o c C →
        AbcReaches Q e o e b A B C r ∧ AbcGapOutside Q e o e b A B C v) ∧
  ∀ a b c n r, AbcPoint Q e o a b c n r →
    (∃ m, AbcLargerPair Q e o a b c m) ∧
    ∀ A B C, AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
      (∀ d v, IntrinsicSum Q e e d → am_mul Q e o r r v →
        (AbcCap Q e o n d ↔ AbcAccept Q e o a b A B C v e)) ∧
      (∀ u v, rc_count Q e o u → (¬ SameRow Q u o) → AbcAcceptsImage Q e o a b A B C v u →
        (AbcGapOutside Q e o a b A B C v ↔ Smaller Q e o a u ∨ Smaller Q e o b u)) ∧
      ∀ s v d, rc_count Q e o s → (¬ SameRow Q s o) → am_mul Q e o s s v →
        IntrinsicSum Q e e d →
        (∀ g, rc_count Q e o g → (¬ SameRow Q g o) → Within Q e o g a → Within Q e o g b →
          AbcAccept Q e o a b A B C v g →
          (∀ u t, am_mul Q e o c c u → am_mul Q e o d v t → Within Q e o u t) ∧
          ∀ k m x y z, rpow_at Q e o d k m → AbcReading Q e o c s k m x y z → Within Q e o x z) ∧
        (∀ u k l x y z, am_mul Q e o c c u → IntrinsicSum Q k e l → rpow_at Q e o c k x →
          rpow_at Q e o s l y → rpow_at Q e o d l z → Smaller Q e o y x → Within Q e o z u →
          AbcGapOutside Q e o a b A B C v) ∧
        (∀ q t g k j i x y z, rc_count Q e o q → (¬ SameRow Q q o) → am_mul Q e o v q t →
          rc_count Q e o g → (¬ SameRow Q g o) → Within Q e o g a → Within Q e o g b →
          AbcAccept Q e o a b A B C t g → rpow_at Q e o d k j → rpow_at Q e o q k i →
          Within Q e o i v → AbcReading Q e o c s k j x y z → Within Q e o x z) ∧
        (∀ k, rc_count Q e o k → AbcOutsideAt Q e o a b A B C k v →
          AbcGapOutside Q e o a b A B C v ∧
          ∀ m, AbcLargerPair Q e o a b c m →
            ∃ q x, rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ rpow_at Q e o q k x ∧ Smaller Q e o v x ∧
              ∀ i t, rc_count Q e o i → am_mul Q e o v i t → (CountDvd Q e o m t ↔ CountDvd Q e o q i)) ∧
        ∀ m t, AbcLargerPair Q e o a b c m → AbcReaches Q e o a b A B C s →
          AbcGapOutside Q e o a b A B C v → IntrinsicSum Q d e t →
          ∃ p j z, CountPrime Q e o p ∧ CountMultiplicity Q e o p m j ∧
            Within Q e o t j ∧ rpow_at Q e o p t z ∧ CountDvd Q e o z m

theorem abc_second_laws (w : rw_marked Q e o f M D P) : AbcSecondLaws Q e o := by
  refine ⟨abc_pair_uniform w,abc_pair_residual_bound w,abc_outside_iff_uniform w,fun _ => abc_outside_unbounded w,?_⟩
  intro a b c n r point
  refine ⟨abc_larger_pair w point,?_⟩
  intro A B C ia ib ic
  refine ⟨fun _ _ => abc_two_accept w point ia ib ic,
    fun _ _ => abc_outside_iff w point.1 point.2.1,?_⟩
  intro s v d hs ns ss two
  exact ⟨fun _ hg ng ga gb hit => abc_second_bound w point ia ib ic hs ns ss hg ng ga gb hit two,
    fun _ _ _ _ _ _ => abc_large_outside w point ia ib ic hs ns ss two,
    fun _ _ _ _ _ _ _ _ _ hq nq vq hg ng ga gb hit =>
      abc_allowed_factor w point ia ib ic hs ns ss hq nq vq hg ng ga gb hit two,
    fun _ hk all => ⟨abc_outside_unit w hk (count_mul w hs hs ss) (aq_live w ss ns ns) all,
      fun _ pair => abc_pair_residual_large w point ia ib ic pair hk (count_mul w hs hs ss) all⟩,
    fun _ _ pair reach outside => abc_larger_cube w point ia ib ic pair hs reach ss outside two⟩

#print axioms AbcSecondLaws
#print axioms abc_second_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
