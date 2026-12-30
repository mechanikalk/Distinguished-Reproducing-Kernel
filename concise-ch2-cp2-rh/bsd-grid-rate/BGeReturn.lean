import BGeOrigin
import BGeRank
import BGeSupply
import BGeMeasure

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

/-- Keep the original question and its prior readings. All finite sets
    and all eligible trials are tested on the same pass of the same row. -/
def BGeResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BHsResult Q e o K L ∧
  (∀ A, Whole Q e o A → ¬ SameRow Q A o →
    ∃ h r, BUMask Q e o A o h ∧ ¬ SameRow Q h o ∧
      rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o o r ∧
      (∀ x y, BVOne Q o x y → BCeIn Q e o r x y) ∧
      (∀ C, ¬ BCeTrial Q e o A o e C (BVOne Q o)) ∧
      (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
        (∃ v u c, BGeTerms Q e o A o p o e (BVOne Q o) v u c) ∧
        ∀ v u c, BGeTerms Q e o A o p o e (BVOne Q o) v u c →
          BGeRead Q e o (BFsInside Q e o p) (BUCoeff Q e o A o h) v u) ∧
  (∀ k, rc_count Q e o k →
    ∃ t m v, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
      am_mul Q e o k m v ∧ Within Q e o v t ∧
      ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BGePair Q e o t m G) ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ t m, rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m → BGePair Q e o t m G) ∧
    (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ a b, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
        BGeRead Q e o (BFsInside Q e o t) G a b ∧
        (∃ R, BOData Q e o R ∧ BOThin Q e o R ∧
          ∀ n x y z u v, BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BFsInside Q e o t) G)) n x →
            BOTotal Q e o (BAOnes Q e) n y → BOTotal Q e o R n z →
            am_mul Q e o b x u → am_mul Q e o a y v → IntrinsicSum Q z v u) ∧
        (∀ c d x y, rc_count Q e o c → rc_count Q e o d →
          BGeRead Q e o (BFsInside Q e o t) G c d →
          am_mul Q e o a d x → am_mul Q e o b c y → SameRow Q x y) ∧
        ∀ j c, IntrinsicSum Q i e j → IntrinsicSum Q a c o →
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
            BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c b)) ∧
    (∀ p t q d a b, CountPrime Q e o p → rc_count Q e o t → am_mul Q e o p t q →
      ¬ CountDvd Q e o p t → rc_count Q e o d → IntrinsicSum Q d e p →
      rc_count Q e o a → rc_count Q e o b → BGeRead Q e o (BFsInside Q e o t) G a b →
        BGeGain Q e o A B h i p d q a b G) ∧
    ∀ j, IntrinsicSum Q i e j →
      (∀ p d v y N u, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        rc_count Q e o d → IntrinsicSum Q d e p → rpow_at Q e o p j v →
        rpow_at Q e o d i y → rc_count Q e o N → am_mul Q e o N y u →
          (BGeRead Q e o (BFsInside Q e o p) G v u ↔ BUCount Q e o A B p N)) ∧
      (∀ r p C F, rc_count Q e o r → Box Q e o A r → Box Q e o B r → CountPrime Q e o p →
        ¬ CountDvd Q e o p h → BCeWide Q e o r p →
        BCeTrial Q e o A B j C F → (∀ x y, F x y → BCeIn Q e o r x y) →
        (∃ v u c, BGeTerms Q e o A B p i j F v u c) ∧
        ∀ v u c, BGeTerms Q e o A B p i j F v u c →
          (BVPick Q e o A B j C F ↔ BGeRead Q e o (BFsInside Q e o p) G v u) ∧
          (BVPick Q e o A B j C F →
            (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BGeRead Q e o (fun n => ¬ BFsInside Q e o p n) G c u)) ∧
          (BGeRead Q e o (fun n => ¬ BFsInside Q e o p n) G c u →
            (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BVPick Q e o A B j C F))) ∧
      (¬ SameRow Q h o → (BUIndependent Q e o A B j ↔
        ∃ C F r p v u c, BCeTrial Q e o A B j C F ∧ rc_count Q e o r ∧
        Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
        CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
        BGeTerms Q e o A B p i j F v u c ∧ BGeRead Q e o (BFsInside Q e o p) G v u))

theorem bge_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BGeResult Q e o K L := by
  refine ⟨bhs_result w sol ee kc lc,bge_origin w,fun _ => bge_every w,?_⟩
  intro A B h hA hB mask i G path
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  refine ⟨fun _ _ => bge_supply w hA hB mask path,?_,fun _ _ _ _ _ _ => bge_fresh w hA hB mask path,?_⟩
  · intro t ht nt
    obtain ⟨m,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) ht
    obtain ⟨a,b,_,_,ha,na,hb,nb,_,_,rate,_⟩ := bge_supply w hA hB mask path ht nt scan
    have ok := bfs_inside w ht
    have out := bo_repeat_data w (bfs_keep w data ok)
    exact ⟨a,b,ha,na,hb,nb,rate,bge_measure w out ha hb rate,
      fun _ _ _ _ hc hd => bge_rigid w ha hb hc hd out rate,
      fun _ _ ij => bge_layer w src path ij ok ha hb nb rate⟩
  intro j ij
  refine ⟨fun _ _ _ _ _ _ => bge_exact w hA hB mask path ij,?_,
    fun nh => bge_rank w hA hB mask path nh ij⟩
  intro r p C F hr ar br hp ph wide trial inside
  exact ⟨bge_terms w hr ar br hp wide (bce_list trial inside) hi ij,
    fun _ _ _ => bge_joint w hA hB mask path ij hr ar br hp ph wide trial inside⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bge_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BGeResult Q e o K L ∧ hs_member K L (BGeResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bge_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BGeResult
#print axioms bge_result
#print axioms bge_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
