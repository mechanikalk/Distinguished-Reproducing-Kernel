import BRmJoin
import BRmAbsolute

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

/-- Test the two fixed families with their own marked grids. Their
    signed difference is the sum of the complete blocks and the last
    blocks. A single cutoff controls all the latter in magnitude. -/
theorem brm_marks (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j) :
    (BVPick Q e o A B i C H ∧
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
                CountRead Q e o (BVLeft Q e o A B p (BVInsert Q H a c)) m y s)) n) o n x := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bo_repeat_data w data
  have ok := bsm_pair w sol ee kc lc hA hB mask nh path ij (C:=C) (H:=H) (a:=a) (c:=c)
  constructor
  · intro picks k hk nk
    obtain ⟨d,hd,both⟩ := ok.mp picks
    have small := bcv_first w hA hB mask nh (bo_more path ij)
    obtain ⟨l,hl,late⟩ := brm_absolute w out small hk nk
    obtain ⟨b,hb,cut⟩ := bb_middle_after w hd hl
    refine ⟨b,hb,?_⟩
    intro r z n hr br rr hn nz
    obtain ⟨dr,lr,_⟩ := cut r br
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    have weight := bfs_keep w (bl_data w out) (bqr_test w ht nt)
    obtain ⟨x,read⟩ := bo_exists w (bl_at_data w out weight hn) (rc_null am_refl) hn
    have after := (bqr_weight w hr rr cover only nz).mp read
    obtain ⟨g,full⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
    obtain ⟨_,v,p,y,q,_,_,last,past,edge,mag,py,_,_,box,_⟩ := brm_join w data hr rr hn nz full
    obtain ⟨u,xv,old,now⟩ := both r z n v x hr dr rr hn nz last after
    exact ⟨v,x,u,p,y,q,last,after,past,edge,mag,py,xv,box,
      fun i s bn => late r z n q i s hr lr rr hn (cut n bn).2.1 nz mag,old,now⟩
  intro all
  obtain ⟨b,hb,both⟩ := all e (count_one w) (am_one_live w)
  refine ok.mpr ⟨b,hb,?_⟩
  intro r z n v x hr br rr hn nz last after
  obtain ⟨p,q,u,_,_,_,left,right,_,_,_,_,pq,_,_,old,now⟩ := both r z n hr br rr hn nz
  have pv := bk_same w (bfs_keep w (bk_at_data w data hn) (bfs_neg (bsm_test w hr))) left last
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have weight := bfs_keep w (bl_data w out) (bqr_test w ht nt)
  have qx := bk_same w (bl_at_data w out weight hn)
    ((bqr_weight w hr rr cover only nz).mpr right) ((bqr_weight w hr rr cover only nz).mpr after)
  exact ⟨u,(ag_rows w qx pv am_refl).mp pq,old,bsm_end w now qx⟩

#print axioms brm_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
