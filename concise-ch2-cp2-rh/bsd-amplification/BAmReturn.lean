import BAmJoint
import BAmCross
import BAmAccess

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

/-- The same signed totals fix the prime factor at every depth.
    One can test growth on a single progression even if it excludes
    every sign of an entire independent selection. -/
def BAmResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BOrResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧ CountDvd Q e o d h ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ p n c a v z d x y s,
          rc_count Q e o p → ¬ SameRow Q p o → Within Q e o b c → rc_count Q e o n →
          CountDivision Q e o p n c a → BKAt Q e o G n p v →
          rc_count Q e o z → am_mul Q e o z c d → Within Q e o d p →
          am_mul Q e o k v x → am_mul Q e o z x y → am_mul Q e o n n s → Box Q e o y s) ∧
      (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ c p q n m a d v u x y z g t,
          rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
          rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o q → ¬ SameRow Q q o →
          rc_count Q e o n → rc_count Q e o m →
          CountDivision Q e o p n c a → CountDivision Q e o q m c d →
          BKAt Q e o G n p v → BKAt Q e o G m q u →
          am_mul Q e o q v x → am_mul Q e o p u y → IntrinsicSum Q z y x →
          am_mul Q e o k z g → am_mul Q e o n m t → Box Q e o g t) ∧
      (∀ F, BVList Q e o A B i F →
        (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ b, rc_count Q e o b ∧ ∀ c z t, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → rc_count Q e o z → rc_count Q e o t →
            ∃ p a n d v x y s, ¬ Within Q e o p t ∧ BOrLoss Q e o A B h F G c p a n ∧
              am_mul Q e o z c d ∧ Within Q e o d p ∧
              BKAt Q e o (BODiv Q e o G) n p v ∧ am_mul Q e o k v x ∧
              am_mul Q e o z x y ∧ am_mul Q e o n n s ∧ Box Q e o y s) ∧
        (∃ a m b, rc_count Q e o a ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
          rc_count Q e o b ∧ CountDvd Q e o h m ∧
          ∀ X₀ Y₀, F X₀ Y₀ →
            ∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂ ∧
              ¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h ∧
              CountDvd Q e o q₁ m ∧ CountDvd Q e o q₂ m ∧
              am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧
              ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
                Within Q e o b c → CongruentCount Q e o m c a →
                Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧
                (∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c) ∧
                ∀ p, CountPrime Q e o p → Smaller Q e o c p →
                  ¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c)) ∧
      (∀ p r g, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        (BAmReading Q e o G d p r g ↔
          BOTotal Q e o (BAOnes Q e) i r ∧ IntrinsicSum Q g r p)) ∧
      (∃ r, BOTotal Q e o (BAOnes Q e) i r ∧
        ∀ a₁ m₁, rc_count Q e o a₁ → rc_count Q e o m₁ → ¬ SameRow Q m₁ o →
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔
            ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
            ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
              Within Q e o b c → CongruentCount Q e o m₁ c a₁ → ∃ p a n v g x t s,
                BOrLoss Q e o A B h (fun _ _ => False) (BUCoeff Q e o A B h) c p a n ∧
                BKAt Q e o G n p v ∧
                BAmReading Q e o G d p r g ∧ am_mul Q e o g v x ∧
                am_mul Q e o k x t ∧ am_mul Q e o n n s ∧ Box Q e o t s)) ∧
      ∀ j, IntrinsicSum Q i e j →
        ∃ r, BOTotal Q e o (BAOnes Q e) j r ∧
          (BUIndependent Q e o A B j ↔
            ∃ C F x y z k, BVPick Q e o A B i C F ∧ BUFree Q e o A B C x ∧
              BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ IntrinsicSum Q y z o ∧
              rc_count Q e o k ∧
              (∀ t, rc_count Q e o t → BVOutside Q e o (fun p =>
                ∃ b r a l m i₁ j₁, Within Q e o t b ∧ Within Q e o t r ∧ IntrinsicSum Q b r p ∧
                  IntrinsicSum Q l e i₁ ∧ IntrinsicSum Q m e j₁ ∧
                  BVCell Q e o p x y i₁ ∧ BVCell Q e o p x z j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
                  BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m ∧
                  (∀ u v, rc_count Q e o u → am_mul Q e o u b v → Within Q e o v p → Within Q e o u k) ∧
                  (∀ u v, rc_count Q e o u → am_mul Q e o u r v → Within Q e o v p → Within Q e o u k))) ∧
              ∃ a₁ m₁ b₁, rc_count Q e o a₁ ∧ rc_count Q e o m₁ ∧ ¬ SameRow Q m₁ o ∧
                rc_count Q e o b₁ ∧
                CountDvd Q e o h m₁ ∧
                (∀ X₀ Y₀, BVInsert Q F x y X₀ Y₀ →
                  ∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂ ∧
                    ¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h ∧
                    CountDvd Q e o q₁ m₁ ∧ CountDvd Q e o q₂ m₁ ∧
                    am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧
                    ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
                      Within Q e o b₁ c → CongruentCount Q e o m₁ c a₁ →
                      Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧
                      (∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c) ∧
                      ∀ p, CountPrime Q e o p → Smaller Q e o c p →
                        ¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c) ∧
                (BOFades Q e o (BUCoeff Q e o A B h) j ↔
                  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
                  ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
                    Within Q e o b c → CongruentCount Q e o m₁ c a₁ → ∃ p a n v g x t s,
                      BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o (BODiv Q e o G) n p v ∧
                      BAmReading Q e o (BODiv Q e o G) d p r g ∧ am_mul Q e o g v x ∧
                      am_mul Q e o k x t ∧ am_mul Q e o n n s ∧ Box Q e o t s))

theorem bam_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BAmResult Q e o K L := by
  refine ⟨bor_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  obtain ⟨hh,⟨d,two,hd,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  refine ⟨d,two,hd,cut,?_⟩
  intro i G path
  have law := bu_law w hA hB hh
  obtain ⟨hi,data⟩ := bo_layer w (bu_data w law) path
  have small := bcv_first w hA hB mask nh path
  have triangle := bo_sum_data w (ba_ones w)
  obtain ⟨r,tri⟩ := bo_exists w triangle (rc_null am_refl) hi
  refine ⟨bam_gain w data small,bam_cross w data small,
    fun _ list => ⟨bam_access w hA hB mask nh path list,bam_list w list hh nh⟩,
    fun _ _ _ hp keep => bam_reading w law path hd cut hp keep,
    ⟨r,tri,fun _ _ ha hm nm =>
      bam_test w hA hB mask nh (bo_begin am_refl) (bv_empty am_refl) path hd cut ha hm nm tri⟩,?_⟩
  intro j ij
  obtain ⟨s,read⟩ := bo_exists w triangle (rc_null am_refl) (rc_succ hi ij)
  exact ⟨s,read,bam_joint w hA hB mask nh path ij hd cut read⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bam_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BAmResult Q e o K L ∧ hs_member K L (BAmResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bam_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BAmResult
#print axioms bam_result
#print axioms bam_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
