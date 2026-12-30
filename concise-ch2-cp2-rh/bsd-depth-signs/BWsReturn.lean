import BWsRank
import BWsDetect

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

/-- Negative charge at the tested depth, with a common finite
    restriction for every earlier path. Keep the original coefficient
    row and the original independence and fading statements. -/
def BWsResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMdResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        ∀ r, rc_count Q e o r → IntrinsicSum Q j r i →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∀ u n, rc_count Q e o u → ¬ SameRow Q u o → CountDvd Q e o t u →
          (∀ p, CountPrime Q e o p → Within Q e o p n →
            (¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p)) →
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p) →
        ∀ d, rc_count Q e o d → IntrinsicSum Q d r k →
        ∀ l x y a b, rc_count Q e o n → rc_count Q e o l → ¬ SameRow Q l o →
          BACovers Q e o n l →
          BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o u H)) l) o n x →
          BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n y →
          am_mul Q e o k x a → am_mul Q e o d y b → Within Q e o b a) ∧
      (BOThin Q e o G →
        (∀ p, IntrinsicSum Q e e p → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          (∀ b, rc_count Q e o b → ¬ SameRow Q b o →
            ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t G)) p b n) ∧
          BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) ∧
        (∀ t, rc_count Q e o t → ¬ SameRow Q t o → ∀ b, rc_count Q e o b →
          ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
              ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ (∀ x y z d u r, ZRational Q e o x → ZRational Q e o y →
                BUError Q e o A B x y z → rc_count Q e o d → ¬ SameRow Q d o →
                Whole Q e o u → am_mul Q e o d z u → am_mul Q e o u u r →
                Within Q e o d b → Within Q e o r b →
                (BUProbe Q e o A B p x y ↔ BUPoint Q e o A B x y))) ∧
            BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
            BWsTogether Q e o (BUCoeff Q e o A B h) i G s) ∧
        (∀ x y, ZRational Q e o x → ZRational Q e o y →
          (BUPoint Q e o A B x y ↔
            ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
              ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
                BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ BUProbe Q e o A B p x y)) ∧
        ∀ U', BVOutside Q e o U' → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
              ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ U' p) ∧
            BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
            BWsTogether Q e o (BUCoeff Q e o A B h) i G s)) ∧
    ∀ i, (BWsRun Q e o A B h i → BUIndependent Q e o A B i) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i →
        (BUIndependent Q e o A B i ↔ BWsRun Q e o A B h i))

theorem bws_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BWsResult Q e o K L := by
  refine ⟨bmd_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨?_,fun _ => ⟨bws_chain w hA hB mask nh,bws_rank w hA hB mask nh⟩⟩
  intro i G path
  refine ⟨?_,fun thin => ⟨fun _ two _ => bws_tail w hA hB mask nh path thin two,
    fun _ ht nt _ => bws_window w hA hB mask nh path thin ht nt,
    fun _ _ => bws_detect w hA hB mask nh path thin,
    fun _ good _ => bws_restrict w hA hB mask nh path thin good⟩⟩
  intro j H early r hr jr t ht nt u n hu nu tu keep k hk nk big d hd dr l x y a b
  exact bws_across w (bu_reading w hA hB mask).1 (bu_start am_refl am_refl)
    path early hr jr ht nt hu nu tu keep hk nk big hd dr

/-- The locked input. Record the result only after constructing it. -/
theorem bws_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BWsResult Q e o K L ∧ hs_member K L (BWsResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bws_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BWsResult
#print axioms bws_result
#print axioms bws_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
