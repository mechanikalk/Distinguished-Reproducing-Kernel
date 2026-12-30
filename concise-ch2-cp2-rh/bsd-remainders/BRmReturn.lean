import BRmSquare
import BRmMarks
import BRmDetect
import BRmWeight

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

/-- For the actual layers at every depth, remove the final partial
    blocks of all large prime spacings together. The proof bounds
    their magnitudes before summing across primes. It preserves the
    two fixed families, without assuming either one exists. -/
def BRmResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSmResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ n d q r t a y x s,
        rc_count Q e o n → rc_count Q e o d → CountDivision Q e o d n q r →
        IntrinsicSum Q r e t → rc_count Q e o q → ¬ SameRow Q q o → Within Q e o b q →
        BOScan Q e o G o q a → am_mul Q e o t a y → am_mul Q e o d y x →
        am_mul Q e o n n s → ∀ z, am_mul Q e o k x z → Box Q e o z s) ∧
    (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧
        ∀ r z n u x s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o b n → Within Q e o n z →
          BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o G n))) o n u →
          am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s) ∧
    (∀ j, rc_count Q e o j →
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ r z l n u x s,
        rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z → am_mul Q e o r j l →
        rc_count Q e o n → Within Q e o b n → Within Q e o n z → Within Q e o n l →
        BOScan Q e o (BSmSize Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n u →
        am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s) ∧
    (∀ I k, BOData Q e o I → rc_count Q e o k → ¬ SameRow Q k o →
      ((∃ b, rc_count Q e o b ∧
        ∀ r z n v x u, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          Within Q e o b n →
          (∃ g l s, BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
        (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n g ∧
            am_mul Q e o k g l ∧ am_mul Q e o n n s ∧ Box Q e o l s) →
          BOScan Q e o (BFsKeep Q o
            (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
          BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
          BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u →
          IntrinsicSum Q x v u) ↔ BOAgree Q e o (BODiv Q e o G) I)) ∧
    (∀ r z n x, rc_count Q e o r → am_mul Q e o r r z → rc_count Q e o n →
      Within Q e o n z → BOTotal Q e o (BODiv Q e o G) n x →
      ∃ a v u y c l, BOScan Q e o (BFsKeep Q o
          (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a ∧
        BOScan Q e o (BFsKeep Q o
          (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v ∧
        BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n u ∧
        BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n)) o n y ∧
        BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n))) o n c ∧
        IntrinsicSum Q u y v ∧ IntrinsicSum Q a u l ∧ IntrinsicSum Q l y x ∧ Box Q e o y c ∧
        Whole Q e o l) ∧
    ∀ j, IntrinsicSum Q i e j →
      (∀ C H a c, ((BVPick Q e o A B i C H ∧
          BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q H a c)) ↔
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧
          ∀ r z n, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
            rc_count Q e o n → Within Q e o n z →
            ∃ v x u l y g, BOScan Q e o (BFsKeep Q o
                (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v ∧
            BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x ∧
              BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n l ∧
              BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n)) o n y ∧
              BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n))) o n g ∧
              IntrinsicSum Q l y v ∧ IntrinsicSum Q x v u ∧ Box Q e o y g ∧
              (∀ d s, Within Q e o b n → am_mul Q e o k g d → am_mul Q e o n n s → Box Q e o d s) ∧
              BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                  ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                    CountRead Q e o (BVLeft Q e o A B p H) m y s)) n) o n u ∧
              BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                  ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c) ∧
                    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
          ∃ b, rc_count Q e o b ∧ ∀ r n a u l x s, rc_count Q e o r → ¬ SameRow Q r o →
            Within Q e o b r → am_mul Q e o r r n →
            BOScan Q e o (BFsKeep Q o
            (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
            BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n u →
            IntrinsicSum Q a u l → am_mul Q e o m l x → am_mul Q e o n n s → Box Q e o x s)

theorem brm_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRmResult Q e o K L := by
  refine ⟨bsm_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have small := bcv_first w hA hB mask nh path
  refine ⟨fun _ => brm_weight w data small,fun _ => brm_absolute w data small,
    brm_short w hA hB mask path,fun _ _ => brm_detect w hA hB mask path,
    fun _ _ _ _ => brm_join w data,?_⟩
  intro j ij
  have next := bo_more path ij
  have chord := bwn_chord w (bo_repeat_data w data) (bwn_shift w hA hB mask nh next)
  exact ⟨fun _ _ _ _ => brm_marks w sol ee kc lc hA hB mask nh path ij,
    (bwn_square w src next chord).trans (brm_square w data (bcv_first w hA hB mask nh next))⟩

/-- The locked input. Record the result only after constructing it. -/
theorem brm_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BRmResult Q e o K L ∧ hs_member K L (BRmResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := brm_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BRmResult
#print axioms brm_result
#print axioms brm_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
