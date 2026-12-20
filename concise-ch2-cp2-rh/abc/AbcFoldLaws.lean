import AbcFoldPrime
import AbcFoldUnique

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

/-- The fixed-degree and unbounded-degree comparisons are equivalences.
    They leave the large repetition estimate as an open question. -/
def AbcFoldLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ H, rc_count Q e o H →
    ∃ B t, AbcFoldBase Q e o H B ∧ AbcFoldPrefix Q e o H B ∧
      (∀ b, AbcFoldBase Q e o H b → SameRow Q B b) ∧
      rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcFoldPeriod Q e o H t ∧
      (∀ j, rc_count Q e o j → (AbcFoldPeriod Q e o H j ↔ CountDvd Q e o t j)) ∧
      (∀ n r, rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
        ∃ u, AbcFoldRough Q e o H n u ∧ (¬ SameRow Q u o) ∧ CountDvd Q e o u r ∧
          (∀ v, AbcFoldRough Q e o H n v → SameRow Q u v) ∧
          ∀ v, am_mul Q e o B u v → CountDvd Q e o r v) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) →
        (AbcUniform Q e o ↔ AbcFoldQuestion Q e o H d) ∧
        (∀ x y z m s u, AbcPoint Q e o x y z m s → AbcFoldPair Q e o H d x z →
          AbcFoldRough Q e o H m u → am_mul Q e o B u s ∧
            ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H → CountDvd Q e o i y) ∧
        (∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
          ∃ j F, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o F ∧
            (¬ SameRow Q F o) ∧ AbcFoldCost Q e o t d k j F ∧
            ∀ J G, AbcFoldCost Q e o t d k J G → SameRow Q j J ∧ SameRow Q F G) ∧
        ∀ a b c n r, AbcPoint Q e o a b c n r →
          ∃ x y z m s, AbcFoldImage Q e o H d c n x y z m s ∧
            ∀ k j F I J, AbcFoldCost Q e o t d k j F → rc_count Q e o I → (¬ SameRow Q I o) →
              am_mul Q e o I F J → AbcEstimate Q e o z s j I → AbcEstimate Q e o c r k J) ∧
  (∀ d H, rc_count Q e o d → (¬ SameRow Q d o) → am_mul Q e o d d H →
    (∀ x y z m t, AbcFoldTrial Q e o H d x y z m t →
      ∃ v a U, AbcFoldRecord Q e o H d x y z m t v a U ∧
        ∀ V A W, AbcFoldRecord Q e o H d x y z m t V A W →
          SameRow Q v V ∧ SameRow Q a A ∧ SameRow Q U W) ∧
    ∀ x y z m t v a U V, AbcFoldRecord Q e o H d x y z m t v a U → am_mul Q e o v U V →
      (∀ W A R, am_mul Q e o t V W → am_mul Q e o a z A → am_mul Q e o d W R →
        Within Q e o W A ∧ Within Q e o A R) ∧
      ∀ N B L, rc_count Q e o N → am_mul Q e o N a B → Within Q e o V B → am_mul Q e o N d L →
        ∀ C, am_mul Q e o L t C → Within Q e o z C) ∧
  (∀ d H u g v n x z a, CountPrime Q e o d → am_mul Q e o d d H →
    AbcFoldSource Q e o H d u g v n x z → AbcFoldRough Q e o H n a →
    ∃ U, AbcFoldReading Q e o u v n x z U ∧
      (∀ V, AbcFoldReading Q e o u v n x z V → SameRow Q U V) ∧
      ∀ i, rc_count Q e o i → CountDvd Q e o i U → CongruentCount Q e o d i e) ∧
  (AbcUniform Q e o ↔ AbcFoldPrimes Q e o) ∧
  (AbcUniform Q e o ↔ AbcFoldDiagonal Q e o) ∧ (AbcUniform Q e o ↔ AbcFoldTarget Q e o)

theorem abc_fold_laws (w : rw_marked Q e o f M D P) : AbcFoldLaws Q e o := by
  refine ⟨?_,?_,?_,abc_fold_primes w,abc_fold_diagonal w,abc_fold_target w⟩
  · intro H hH
    obtain ⟨B,base,cut,unique⟩ := abc_fold_base w hH
    obtain ⟨t,ht,nt,per,first⟩ := abc_fold_minimum w hH
    refine ⟨B,t,base,cut,unique,ht,nt,per,first,fun _ _ => abc_fold_rough w hH cut,?_⟩
    intro d hd nd
    refine ⟨abc_fold_iff w hH base cut ht nt per hd nd,?_,?_,
      fun _ _ _ _ _ => abc_fold_send w ht nt per hd nd⟩
    · intro x y z m s u point pair rough
      exact ⟨abc_fold_exact w hH base cut point pair rough,fun _ => abc_fold_small w point pair⟩
    intro k hk nk
    obtain ⟨j,F,hj,nj,hF,nF,cost⟩ := abc_fold_cost w ht nt hd nd hk nk
    exact ⟨j,F,hj,nj,hF,nF,cost,fun _ _ => abc_fold_cost_unique w cost⟩
  · intro d H hd nd dd
    refine ⟨?_,?_⟩
    · intro x y z m t trial
      obtain ⟨v,a,U,data⟩ := abc_fold_record w hd nd dd trial
      exact ⟨v,a,U,data,fun _ _ _ => abc_fold_unique w (count_mul w hd hd dd) hd nd data⟩
    intro x y z m t v a U V data vU
    exact ⟨fun _ _ _ => abc_fold_measure w hd nd data vU,
      fun _ _ _ hN => abc_fold_bound w hd nd data hN vU⟩
  intro d H u g v n x z a hd dd src ra
  obtain ⟨U,read,unique,div,_⟩ := abc_fold_present w hd dd src ra
  exact ⟨U,read,unique,div⟩

#print axioms AbcFoldLaws
#print axioms abc_fold_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
