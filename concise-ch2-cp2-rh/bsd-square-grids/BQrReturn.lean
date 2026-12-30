import BQrCollect
import BQrIncrement
import BQrBalance
import BQrNext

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

/-- At a single depth of the original coefficient, use the same
    returned squares to read the marks, split the signed totals and
    recover the contribution to the next divisor pass. The estimate
    on that contribution only requires fading at the current depth. -/
def BQrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BFsResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BUIndependent Q e o A B i ↔
      ∃ C H b, rc_count Q e o b ∧
        ∀ r z p x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p z →
          BLWeight Q e o G p x →
          ¬ CountDvd Q e o p h ∧
          ∃ m a s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
            CountRead Q e o (BVLeft Q e o A B p H) m a s ∧ SameRow Q a x) ∧
    (BUIndependent Q e o A B i ↔
      ∃ C H b, rc_count Q e o b ∧
        ∀ r z n v, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          BOScan Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n v →
          BOScan Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
              (fun p a => ¬ CountDvd Q e o p h ∧
                ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n v) ∧
    (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      ∃ T, SameViews Q T ∧ (∀ a, T e a ↔ Q r a) ∧
        ∀ z n x y, RRReads Q e z T → rc_count Q e o n → Within Q e o n z →
          BOTotal Q e o G n x → BOTotal Q e o (BODiv Q e o G) n y →
          ∃ a b c d u v k l,
            BOTotal Q e o (BFsKeep Q o
               (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n a ∧
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) G) n) o n b ∧
            IntrinsicSum Q a b x ∧
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BUCoeff Q e o A B h)) n) o n c ∧
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n d ∧
            am_mul Q e o i d u ∧ IntrinsicSum Q c u b ∧
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n v ∧
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLIndex Q)) n) o n k ∧
            IntrinsicSum Q b v k ∧
            BOScan Q e o (BFsKeep Q o (fun d => ¬ (CountPrime Q e o d ∧ ¬ Within Q e o d r)) (BKAt Q e o G n)) o n l ∧
            IntrinsicSum Q d l y) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i →
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ b, rc_count Q e o b ∧
          ∀ r z n u x s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
            rc_count Q e o n → Within Q e o b n → Within Q e o n z →
            BOScan Q e o (BLAt Q e o G
              (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n u →
            am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s) ∧
      ∀ j, IntrinsicSum Q i e j → (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
          ∃ b, rc_count Q e o b ∧ ∀ r n v x y, rc_count Q e o r → ¬ SameRow Q r o →
            Within Q e o b r → am_mul Q e o r r n →
            BOScan Q e o (BFsKeep Q o (fun d => ¬ (CountPrime Q e o d ∧ ¬ Within Q e o d r)) (BKAt Q e o G n)) o n v →
            am_mul Q e o m v x → am_mul Q e o n n y → Box Q e o x y))

theorem bqr_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BQrResult Q e o K L := by
  refine ⟨bfs_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  refine ⟨bqr_marks w sol ee kc lc hA hB mask nh path,
    bqr_collect w sol ee kc lc hA hB mask nh path,?_,?_⟩
  · intro r hr nr
    obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hr nr
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    refine ⟨T,ok,first,?_⟩
    intro z n x y ret hn nz full more
    have rr := (rr_sign_square w sol ee ok first).mp ret
    obtain ⟨a,b,inside,outer,ab⟩ := bqr_fold w data fac hr rr ht nt cover hn nz full
    obtain ⟨c,d,u,base,each,id,cu⟩ :=
      bqr_increment w src (bu_start am_refl am_refl) path hr rr ht nt cover hn nz outer
    obtain ⟨v,k,left,index,bv⟩ := bqr_balance w data one hr rr ht nt cover hn nz outer
    obtain ⟨l,rest⟩ := bo_exists w (bfs_keep w (bk_at_data w data hn) (bfs_neg (bqr_test w ht nt)))
      (rc_null am_refl) hn
    exact ⟨a,b,c,d,u,v,k,l,bqr_inside w cover only inside,
      (bqr_weight w hr rr cover only nz).mp outer,ab,
      (bqr_weight w hr rr cover only nz).mp base,(bqr_weight w hr rr cover only nz).mp each,id,cu,
      (bqr_weight w hr rr cover only nz).mp left,(bqr_weight w hr rr cover only nz).mp index,bv,
      (bqr_rest w hr rr cover only nz).mp rest,
      bqr_pass w data ht nt hn each rest more⟩
  intro fade
  have thin := (bfs_thin w src path).mp fade
  constructor
  · intro m hm nm
    obtain ⟨b,hb,all⟩ := bqr_bound w data thin hm nm
    refine ⟨b,hb,?_⟩
    intro r z n u x s hr br rr hn bn nz read mu sq
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    exact all r z t n u x s hr br rr ht nt cover hn bn nz
      ((bqr_weight w hr rr cover only nz).mpr read) mu sq
  intro j step
  have next := bo_more path step
  have chord := bwn_chord w (bo_repeat_data w data) (bwn_shift w hA hB mask nh next)
  exact (bwn_square w src next chord).trans (bqr_next w data thin)

/-- The locked input. Record the result only after constructing it. -/
theorem bqr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BQrResult Q e o K L ∧ hs_member K L (BQrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bqr_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BQrResult
#print axioms bqr_result
#print axioms bqr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
