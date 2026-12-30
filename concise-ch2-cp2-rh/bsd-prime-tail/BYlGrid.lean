import BYlValue
import BQrBalance
import BLTotal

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At the same endpoint, (v + the unweighted columns) + the
    complementary columns = the inside total + the index columns.
    None of the four scans asks for the full total of G. -/
def BYlGrid (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n r v c : X) : Prop :=
  ∃ s k u t z,
    BOTotal Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n s ∧
    BOScan Q e o (BLAt Q e o G (BFsKeep Q o
      (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLIndex Q)) n) o n k ∧
    BYlPart Q e o G n r u ∧
    BOScan Q e o (BLAt Q e o G (BFsKeep Q o
      (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n c ∧
    IntrinsicSum Q v u t ∧ IntrinsicSum Q t c z ∧ IntrinsicSum Q s k z

theorem byl_grid (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    BYlValue Q e o G n r v ↔ ∃ c, BYlGrid Q e o G n r v c := by
  obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  constructor
  · intro value
    obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    obtain ⟨a,b,inside,outer,ab⟩ := bqr_fold w data fac hr rr ht nt cover hn nz full
    obtain ⟨c,k,left,index,bc⟩ := bqr_balance w data one hr rr ht nt cover hn nz outer
    obtain ⟨u,_,part,_⟩ := byl_packet w data hr rr hn nz
    obtain ⟨d,ak⟩ := (an_group w).reversible.toProbeSum.total a k
    exact ⟨c,a,k,u,x,d,bqr_inside w cover only inside,
      (bqr_weight w hr rr cover only nz).mp index,part,(bqr_weight w hr rr cover only nz).mp left,
      value u x part full,defect_assoc w ab bc ak,ak⟩
  rintro ⟨c,s,k,u,y,d,inner,idx,part,weight,vu,yc,sk⟩ j x other full
  obtain ⟨a,b,inside,outer,ab⟩ := bqr_fold w data fac hr rr ht nt cover hn nz full
  obtain ⟨l,i,left,index,bl⟩ := bqr_balance w data one hr rr ht nt cover hn nz outer
  have sa := bk_same w (bo_sum_data w (bfs_keep w data (bsm_test w hr))) inner
    (bqr_inside w cover only inside)
  have ki := bk_same w (bl_at_data w data (bfs_keep w (bl_index w) (bqr_test w ht nt)) hn)
    ((bqr_weight w hr rr cover only nz).mpr idx) index
  have cl := bk_same w (bl_at_data w data (bfs_keep w (bl_data w data) (bqr_test w ht nt)) hn)
    ((bqr_weight w hr rr cover only nz).mpr weight) left
  have xl := defect_assoc w ab bl ((ag_rows w sa ki am_refl).mp sk)
  have yx := (an_group w).cancel (an_swap w ((ag_rows w am_refl cl am_refl).mp yc)) (an_swap w xl) am_refl
  exact (ag_rows w am_refl (byl_same w data hr rr hn nz part other) yx).mp vu

#print axioms BYlGrid
#print axioms byl_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
