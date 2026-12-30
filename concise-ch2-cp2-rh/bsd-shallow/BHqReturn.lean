import BHqFirst
import BHqOffset
import BHqSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The test on one signed table recovers the original chain at
    every length. The jump at two fixes which length to compare
    with the growth test. No equality of the two verdicts is assumed. -/
def BHqResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BWsResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ s F, BCuList Q e o A B s F → ∀ x y, ZRational Q e o x → ZRational Q e o y →
      BVOutside Q e o (fun p => ∀ i G d r, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        IntrinsicSum Q s d i → IntrinsicSum Q d e r → ∀ u,
          (BHqAt Q e o A B u (BVInsert Q F x y) (BOTotal Q e o G) p ↔
            ((BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ∧ SameRow Q d u) ∨
            (¬ (BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ∧ SameRow Q r u)))) ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ n j, IntrinsicSum Q e e n → CountPrime Q e o n →
        (BGdJump Q e o (BOTotal Q e o G) n j ↔ SameRow Q i j)) ∧
      (∀ k C, BHqChain Q e o A B i (BOTotal Q e o G) k C ↔ BUChain Q e o A B k C) ∧
      (BUIndependent Q e o A B i ↔ BHqRank Q e o A B (BOTotal Q e o G)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o G) ∧
      (BOThin Q e o G →
        ∀ s F, BCuList Q e o A B s F → ∀ d, IntrinsicSum Q s d i →
        ∀ x y, ZRational Q e o x → ZRational Q e o y →
        ((BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ↔
          ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
            ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
              BSpSame Q e o (BUCoeff Q e o A B h) i p ∧
              BHqAt Q e o A B d (BVInsert Q F x y) (BOTotal Q e o G) p))) ∧
    ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) e G →
      ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
        (BUIndependent Q e o A B e ↔
          ∃ x y, ZRational Q e o x ∧ ZRational Q e o y ∧ BPoAt Q e o n n x ∧
            BVOutside Q e o (BHqAt Q e o A B e (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o G)))

theorem bhq_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BHqResult Q e o K L := by

  refine ⟨bws_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ marks _ _ => bhq_offset w hA hB mask nh marks,?_,
    fun _ path _ => bhq_first w hA hB mask nh path⟩
  intro i G path
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  exact ⟨fun _ _ => bhq_depth w hA hB mask path,
    fun _ _ => bhq_chain w hA hB mask nh path,bhq_rank w hA hB mask nh path,
    bo_replace w data data same path am_refl,
    fun thin _ _ marks _ sd _ _ => bhq_support w hA hB mask nh path thin marks sd⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bhq_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BHqResult Q e o K L ∧ hs_member K L (BHqResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bhq_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BHqResult
#print axioms bhq_result
#print axioms bhq_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
