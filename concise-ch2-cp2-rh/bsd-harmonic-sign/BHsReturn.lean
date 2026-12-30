import BHsFit
import BHsLayer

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

/-- The two tests operate on the same equation. The last two bounds
    are consequences of fading. No implication from rank is used. -/
def BHsResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCeResult Q e o K L ∧
  (∃ z, ¬ Aligned Q e z) ∧
  (∀ N, rc_count Q e o N → ∃ l h, BIvHarmonic Q e o N l h) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    (∀ i j C H F G, BCeTrial Q e o A B i C F → BCeTrial Q e o A B j H G →
      (∀ a, (∃ b, F a b) ↔ ∃ b, G a b) → SameRow Q i j ∧ ∀ z, C z ↔ H z) ∧
    (∀ i C F, BCeTrial Q e o A B i C F →
      (BUChain Q e o A B i C ↔ BUClosed Q e o A B C) ∧
      (BUClosed Q e o A B C ↔ ∀ x, C x → BULive Q e o A B x) ∧
      ((∀ x y, F x y → ZRational Q e o x) →
        (∃ G, BVPick Q e o A B i C G ∧ ∀ a, (∃ b, F a b) ↔ ∃ b, G a b) ∨
        ((∀ z, C z) ∧ ∃ x y, F x y ∧ ¬ BULive Q e o A B x ∧
          ∀ a b, F a b → ¬ SameRow Q a x → BULive Q e o A B a))) ∧
    (∀ z, ¬ Aligned Q e z → ∀ i, BUIndependent Q e o A B i ↔
      ∃ C F, BCeTrial Q e o A B i C F ∧ (∀ x y, F x y → ZRational Q e o x) ∧ ¬ C z) ∧
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      (∀ z i C F, ¬ Aligned Q e z → BCeTrial Q e o A B i C F →
        (∀ x y, F x y → ZRational Q e o x) →
        (¬ C z ↔ ∃ U r, BCeTrial Q e o A B i C U ∧
          (∀ a, (∃ b, F a b) ↔ ∃ b, U a b) ∧ rc_count Q e o r ∧
          Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, U x y → BCeIn Q e o r x y) ∧
          ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
            ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
              BCeFit Q e o A B p j i U (BOTotal Q e o G))) ∧
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        ∀ n, rc_count Q e o n →
        (∃ l s, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BCnCovers Q e o n l ∧
          BOScan Q e o (BCnPart Q e o G l) o n s) ∧
        ∃ l z a, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l ∧
          BOTotal Q e o (BSpSlice Q e o G l) n z ∧
          BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n a) ∧
      (∀ k, rc_count Q e o k → BOFades Q e o (BUCoeff Q e o A B h) k →
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
          ∃ b, rc_count Q e o b ∧ ∀ N, rc_count Q e o N → Within Q e o b N →
            BHsBand Q e o (BUCoeff Q e o A B h) k m N) ∧
      ∀ i j G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          BHsRelative Q e o G ∧ BHsRelative Q e o (BSpRough Q e o t G)

theorem bhs_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BHsResult Q e o K L := by
  refine ⟨bce_result w sol ee kc lc,bhs_off w,fun _ => biv_supply w,?_⟩
  intro A B hA hB
  refine ⟨fun _ _ _ _ _ _ => bhs_forced_depth w,?_,fun _ off _ => bhs_rank w hA hB off,?_⟩
  · intro i C F trial
    exact ⟨(bhs_chain w trial).1,(bhs_chain w trial).2,bhs_proper w hA hB trial⟩
  intro h mask nh
  have src := (bu_reading w hA hB mask).1
  refine ⟨fun _ _ _ _ => bhs_fit w hA hB mask nh,?_,
    fun _ hk fade _ => bhs_band w src hk fade,
    fun _ _ _ path ij fade _ => bhs_layer w hA hB mask nh path ij fade⟩
  intro i G path n hn
  have data := (bo_layer w src path).2
  exact ⟨bcn_mass w data hn,bhs_read w data hn⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bhs_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BHsResult Q e o K L ∧ hs_member K L (BHsResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bhs_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BHsResult
#print axioms bhs_result
#print axioms bhs_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
