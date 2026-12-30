import BRmSum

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

/-- On every prefix, use the same spacing split for the double total
    and for the change of weights. The entries at smaller quotients
    keep their original signs. -/
theorem brm_join (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (full : BOTotal Q e o (BODiv Q e o G) n x) :
    ∃ a v u y c l, BOScan Q e o (BFsKeep Q o
        (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a ∧
      BOScan Q e o (BFsKeep Q o
        (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v ∧
      BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n u ∧
      BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n)) o n y ∧
      BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n))) o n c ∧
      IntrinsicSum Q u y v ∧ IntrinsicSum Q a u l ∧ IntrinsicSum Q l y x ∧ Box Q e o y c ∧
      Whole Q e o l := by
  have raw := bk_at_data w data hn
  have test := bsm_test w hr
  obtain ⟨a,left⟩ := bo_exists w (bfs_keep w raw test) (rc_null am_refl) hn
  obtain ⟨v,right⟩ := bo_exists w (bfs_keep w raw (bfs_neg test)) (rc_null am_refl) hn
  obtain ⟨i,_,read,_⟩ := bsm_packet w data hr rr hn nz
  obtain ⟨u,y,c,past,last,mag,uy,box⟩ := brm_sum w (bo_repeat_data w data) hr rr hn nz read
  have vi := bsm_outer w data hr rr hn nz right read
  have uv := (ag_rows w am_refl am_refl (am_rev vi)).mp uy
  obtain ⟨l,au⟩ := (an_group w).reversible.toProbeSum.total a u
  have lx := defect_assoc w au uv (bsm_split w data hr hn left right full)
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have src := bfs_keep w (brm_data w (bo_repeat_data w data) hn).1 (bqr_test w ht nt)
  have hu := bo_signed w src (bqr_scan w (fun _ _ hd nd dn => bqr_keep
    (bqr_outside w hr rr cover only hd nd (within_trans w dn nz)).symm) past)
  exact ⟨a,v,u,y,c,l,left,right,past,last,mag,uv,au,lx,box,
    whole_add w (bo_signed w (bfs_keep w raw test) left) hu au⟩

/-- A proposed sum of the two retained pieces leaves a last-block
    remainder with the same bound. -/
theorem brm_rest (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (full : BOTotal Q e o (BODiv Q e o G) n x)
    (left : BOScan Q e o (BFsKeep Q o
        (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) (BKAt Q e o G n)) o n a)
    (past : BOScan Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmPast Q e o (BODiv Q e o G) n)) o n u)
    (au : IntrinsicSum Q a u l) :
    Whole Q e o l ∧ ∃ y c, BOScan Q e o (BSmSize Q e o (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BRmEnd Q e o (BODiv Q e o G) n))) o n c ∧
      IntrinsicSum Q l y x ∧ Box Q e o y c := by
  obtain ⟨d,_,i,y,c,k,first,_,old,_,mag,_,di,ky,box,hk⟩ := brm_join w data hr rr hn nz full
  have da := bk_same w (bfs_keep w (bk_at_data w data hn) (bsm_test w hr)) first left
  have iu := brm_same w (bo_repeat_data w data) hr rr hn nz old past
  have kl := (an_group w).single ((ag_rows w da iu am_refl).mp di) au
  exact ⟨bo_whole w hk kl,y,c,mag,(ag_rows w kl am_refl am_refl).mp ky,box⟩

#print axioms brm_join
#print axioms brm_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
