import BSmChange
import BSmPlaces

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

/-- A change of representative in the last output of a scan
    preserves its entries at each earlier stage. -/
theorem bsm_end (w : rw_marked Q e o f M D P)
    (read : BOScan Q e o F o n a) (ab : SameRow Q a b) : BOScan Q e o F o n b := by
  rcases bo_cases read with ⟨no,ao⟩|⟨i,u,hi,old,step,entry⟩
  · exact bo_start no (am_trans (am_rev ab) ao)
  refine bo_next hi old step ?_
  rcases entry with ⟨hit,x,nx,ux⟩|⟨miss,ua⟩
  · exact .inl ⟨hit,x,nx,(ag_rows w am_refl am_refl ab).mp ux⟩
  exact .inr ⟨miss,am_trans ua ab⟩

/-- The earlier marks are characterized by adding back the entire
    outside spacing contribution to the new complementary scan.
    Both readings use the cofactor totals of the successor. -/
theorem bsm_prior (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVPick Q e o A B i C H ↔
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
                CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have out := bo_repeat_data w data
  have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have unit := bk_unit w one (bo_more (bo_begin am_refl) oe)
  refine (bsm_places w sol ee kc lc hA hB mask nh path out unit).trans ?_
  constructor
  · rintro ⟨b,hb,all⟩
    refine ⟨b,hb,?_⟩
    intro r z n v x hr br rr hn nz last after
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    have terms := bl_at_data w out (bfs_keep w (bl_data w data) (bqr_test w ht nt)) hn
    obtain ⟨u,old⟩ := bo_exists w terms (rc_null am_refl) hn
    have before := (bqr_weight w hr rr cover only nz).mp old
    exact ⟨u,bsm_change w data one hr rr hn nz last after before,
      all r z n u hr br rr hn nz before⟩
  rintro ⟨b,hb,all⟩
  refine ⟨b,hb,?_⟩
  intro r z n u hr br rr hn nz before
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have terms := bl_at_data w out (bfs_keep w (bl_data w out) (bqr_test w ht nt)) hn
  obtain ⟨x,new⟩ := bo_exists w terms (rc_null am_refl) hn
  have after := (bqr_weight w hr rr cover only nz).mp new
  have outside := bfs_keep w (bk_at_data w data hn) (bfs_neg (bsm_test w hr))
  obtain ⟨v,last⟩ := bo_exists w outside (rc_null am_refl) hn
  obtain ⟨y,xy,test⟩ := all r z n v x hr br rr hn nz last after
  exact bsm_end w test ((an_group w).single xy (bsm_change w data one hr rr hn nz last after before))

#print axioms bsm_end
#print axioms bsm_prior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
