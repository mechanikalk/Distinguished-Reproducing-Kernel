import AbcOccurrenceForward
import AbcOccurrenceExact
import AbcOccurrenceCommon
import AbcOccurrenceValuation
import AbcOccurrenceSharp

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

/-- Testing the rescaled gap through the occurrences gives the
    same answer as testing the three original images. -/
theorem abc_occurrence_gap (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (data : AbcOccurrenceData Q e o n r u g h)
    (hd : rc_count Q e o d) (dh : am_mul Q e o d h x)
    (probe : AbcGapProbe Q e o a b r d i j k) :
    AbcOccurrenceMotion Q e o n x ↔
      CountDvd Q e o a i ∧ CountDvd Q e o b j ∧ CountDvd Q e o c k := by
  obtain ⟨_,hu,_,ru,_,_,gen,factor,nh,uh,_⟩ := data
  refine (gen x (count_mul w hd factor.1 dh)).trans
    (Iff.trans ?_ (abc_gap_iff w point hu ru hd probe))
  exact ⟨fun gx => abc_dvd_cancel w nh (aq_comm w uh (cd_axis w factor.1))
    (aq_comm w dh (cd_axis w factor.1)) gx hu,
    fun ud => abc_dvd_product w ud (cd_self w factor.1) uh dh⟩

/-- The construction, equalities and loss estimates are unconditional.
    Only the last equivalence concerns the unresolved height estimate. -/
def AbcOccurrenceLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, rc_count Q e o n → (¬ SameRow Q n o) → (¬ SameRow Q n e) →
    ∃ r u g h, AbcOccurrenceData Q e o n r u g h ∧
      (∀ s v a b, AbcOccurrenceData Q e o n s v a b →
        SameRow Q r s ∧ SameRow Q u v ∧ SameRow Q g a ∧ SameRow Q h b) ∧
      (SameRow Q g u ↔ ∀ p, CountPrime Q e o p →
        (CountDvd Q e o p n → ∀ j, CountMultiplicity Q e o p n j → ¬ CountDvd Q e o p j) ∧
        ((¬ CountDvd Q e o p n) → ¬ ∃ x, rc_count Q e o x ∧ rpow_at Q e o x p n)) ∧
      (∀ s, rc_count Q e o s → (¬ SameRow Q s o) → CountCoprime Q e o s r →
        (CountDvd Q e o s h ↔ ∃ x, rc_count Q e o x ∧ rpow_at Q e o x s n)) ∧
      ∀ p j i y z, CountPrime Q e o p → CountDvd Q e o p n → CountMultiplicity Q e o p n j →
        rpow_at Q e o p i y → am_mul Q e o p y z →
        (CountDvd Q e o z h ↔ CountDvd Q e o z j ∧
          ∃ x, rc_count Q e o x ∧ rpow_at Q e o x y n)) ∧
  (∀ a b c n r u g h d x i j k, AbcPoint Q e o a b c n r → AbcOccurrenceData Q e o n r u g h →
    rc_count Q e o d → am_mul Q e o d h x → AbcGapProbe Q e o a b r d i j k →
    (AbcOccurrenceMotion Q e o n x ↔
      CountDvd Q e o a i ∧ CountDvd Q e o b j ∧ CountDvd Q e o c k)) ∧
  (∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ n r u, rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
        rc_count Q e o u → (¬ SameRow Q u o) → am_mul Q e o r u n →
        ∃ t x y, rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧
          rpow_at Q e o t k x ∧ am_mul Q e o H u y ∧ Within Q e o x y ∧
          ∀ g h, AbcOccurrenceData Q e o n r u g h → CountDvd Q e o h t ∧
            ∀ z, rpow_at Q e o h k z → Within Q e o z y) ∧
  (AbcUniform Q e o ↔ AbcOccurrenceBound Q e o)

theorem abc_occurrence_laws (w : rw_marked Q e o f M D P) : AbcOccurrenceLaws Q e o := by
  refine ⟨?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => abc_occurrence_gap w,
    fun _ => abc_occurrence_sharp w,abc_occurrence_forward w,abc_occurrence_backward w⟩
  intro n hn nn ne
  obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
  obtain ⟨u,g,h,data⟩ := abc_occurrence_data w hn nn ne rad
  have parts := data
  obtain ⟨_,_,_,_,_,_,_,factor,_⟩ := parts
  exact ⟨r,u,g,h,data,fun _ _ _ _ => abc_occurrence_unique w hn nn data,
    abc_occurrence_exact w hn nn data,fun _ hs ns cop =>
      (abc_occurrence_coprime w hn nn rad factor hs cop).trans (abc_occurrence_power w hn nn hs ns),
    fun _ _ _ _ _ => abc_occurrence_valuation w hn nn rad factor⟩

#print axioms abc_occurrence_gap
#print axioms AbcOccurrenceLaws
#print axioms abc_occurrence_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
