import BSmGrowth
import BSmAdvance
import BSmGroup
import BSmIdentify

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

/-- Fix the curve, its own mask and the current layer. In the next
    layer, a single spacing sum measures the change of a proposed
    selection and determines the cofactor row. Its large prime parts
    satisfy an absolute bound whenever that layer fades. Whether
    the bounds characterize a free extension remains open. -/
def BSmResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BQrResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ n p, rc_count Q e o n → rc_count Q e o p → ¬ SameRow Q p o → Within Q e o p n →
      ∃ u v, BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o p d) (BKAt Q e o G n)) o n u ∧
        BKAt Q e o (BODiv Q e o G) n p v ∧ SameRow Q u v) ∧
    (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      ∃ T, SameViews Q T ∧ (∀ a, T e a ↔ Q r a) ∧
      ∀ z n x, RRReads Q e z T → rc_count Q e o n → Within Q e o n z →
        BOTotal Q e o (BODiv Q e o G) n x →
        ∃ a v u y,
          BOScan Q e o (BFsKeep Q o
            (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a ∧
          BOScan Q e o (BFsKeep Q o
            (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v ∧
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u ∧
          BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n y ∧
          IntrinsicSum Q a v x ∧ SameRow Q v u ∧ Box Q e o u y ∧
          ∀ l k, BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n l →
            BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n k →
            IntrinsicSum Q l v k) ∧
    (∀ I, BOData Q e o I →
      ((∃ b, rc_count Q e o b ∧
        ∀ r z n v x u, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          BOScan Q e o (BFsKeep Q o
            (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
          BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
          BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u →
          IntrinsicSum Q x v u) ↔ BOAgree Q e o (BODiv Q e o G) I)) ∧
    (∀ C H, BVPick Q e o A B i C H ↔
      ∃ b, rc_count Q e o b ∧
        ∀ r z n v x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          BOScan Q e o (BFsKeep Q o
              (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
          ∃ u, IntrinsicSum Q x v u ∧ BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p a => ¬ CountDvd Q e o p h ∧
                ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n u) ∧
    (∀ j C H a c, IntrinsicSum Q i e j →
      ((BVPick Q e o A B i C H ∧
        BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q H a c)) ↔
        ∃ b, rc_count Q e o b ∧
          ∀ r z n v x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
            rc_count Q e o n → Within Q e o n z →
            BOScan Q e o (BFsKeep Q o
                (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
            BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
            ∃ u, IntrinsicSum Q x v u ∧
              BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                  ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                    CountRead Q e o (BVLeft Q e o A B p H) m y s)) n) o n u ∧
              BOScan Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                  ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c) ∧
                    CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x)) ∧
    (BUAdvance Q e o A B i ↔
      ∃ C H a c b, rc_count Q e o b ∧ BUPoint Q e o A B a c ∧
        ∀ r z n v x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          BOScan Q e o (BFsKeep Q o
              (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
          BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
          ∃ u, IntrinsicSum Q x v u ∧
            BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m y s)) n) o n u ∧
            BOScan Q e o (BLAt Q e o (BODiv Q e o G)
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p y => ¬ CountDvd Q e o p h ∧
                ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m (BUSpan Q e o A B C a) (BVInsert Q H a c) ∧
                  CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x) ∧
    ∀ j, IntrinsicSum Q i e j →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
          ∃ b, rc_count Q e o b ∧
            ∀ r n a v x y s, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o b r → am_mul Q e o r r n →
              BOScan Q e o (BFsKeep Q o
                (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
              BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
              am_mul Q e o m a x → am_mul Q e o m v y → am_mul Q e o n n s →
              Box Q e o x s ∧ Box Q e o y s) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j →
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
          ∃ b, rc_count Q e o b ∧
            ∀ r z n a v x y s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
              rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → Within Q e o n z →
              BOScan Q e o (BFsKeep Q o
                (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a →
              BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
                (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
              am_mul Q e o m a x → am_mul Q e o m v y → am_mul Q e o n n s →
              Box Q e o x s ∧ Box Q e o y s)

theorem bsm_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSmResult Q e o K L := by
  refine ⟨bqr_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  refine ⟨fun _ _ hn hp np pn => bsm_each w data hn hp np pn,
    ?_,fun _ other => bsm_identify w data one other,
    fun _ _ => bsm_prior w sol ee kc lc hA hB mask nh path,
    fun _ _ _ _ _ => bsm_pair w sol ee kc lc hA hB mask nh path,
    bsm_advance w sol ee kc lc hA hB mask nh path,?_⟩
  · intro r hr nr
    obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hr nr
    refine ⟨T,ok,first,?_⟩
    intro z n x ret hn nz full
    have rr := (rr_sign_square w sol ee ok first).mp ret
    have raw := bk_at_data w data hn
    have test := bsm_test w hr
    obtain ⟨a,left⟩ := bo_exists w (bfs_keep w raw test) (rc_null am_refl) hn
    obtain ⟨v,right⟩ := bo_exists w (bfs_keep w raw (bfs_neg test)) (rc_null am_refl) hn
    obtain ⟨u,y,prime,mag,box⟩ := bsm_packet w data hr rr hn nz
    exact ⟨a,v,u,y,left,right,prime,mag,bsm_split w data hr hn left right full,
      bsm_outer w data hr rr hn nz right prime,box,
      fun _ _ => bsm_change w data one hr rr hn nz right⟩
  intro j step
  have next := bo_more path step
  have chord := bwn_chord w (bo_repeat_data w data) (bwn_shift w hA hB mask nh next)
  have square := bwn_square w src next chord
  have law := fun (fade : BOFades Q e o (BUCoeff Q e o A B h) j) =>
    bsm_growth w data ((bfs_thin w src next).mp fade)
  refine ⟨⟨?_,fun test => square.mpr (bsm_square w data test)⟩,law⟩
  intro fade m hm nm
  obtain ⟨b,hb,all⟩ := law fade m hm nm
  refine ⟨b,hb,?_⟩
  intro r n a v x y s hr nr br rr
  exact all r n n a v x y s hr br rr (count_mul w hr hr rr) (aq_live w rr nr nr)
    (within_trans w br (count_square_bound w hr rr)) (bo_inside w)

/-- The locked input. Record the result only after constructing it. -/
theorem bsm_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSmResult Q e o K L ∧ hs_member K L (BSmResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsm_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSmResult
#print axioms bsm_result
#print axioms bsm_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
