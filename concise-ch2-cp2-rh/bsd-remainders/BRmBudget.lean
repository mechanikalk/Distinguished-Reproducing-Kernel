import BSmReturn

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

/-- Disjoint large-prime spacings use at most the whole triangle.
    Use only the finite addition of scans here. -/
theorem brm_budget (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z) (sq : am_mul Q e o n n s)
    (scan : BOScan Q e o (BLAt Q e o (BAOnes Q e)
      (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n) o n v) :
    Within Q e o v s := by
  have ones := ba_ones w
  have fac : BBFactors Q e o (BAOnes Q e) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ xe ye ze =>
    am_move w am_one_left (am_rev xe) (am_rev ye) (am_rev ze)
  obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w ones) (rc_null am_refl) hn
  have ok := bfs_inside w ht
  have left := bfs_keep w ones ok
  have rest := bfs_keep w ones (bfs_neg ok)
  have right := bfs_keep w ones (bqr_test w ht nt)
  have zero : rc_count Q e o o := rc_null am_refl
  obtain ⟨a,inside⟩ := bo_exists w (bo_sum_data w left) zero hn
  obtain ⟨i,ri⟩ := bo_exists w (bo_sum_data w rest) zero hn
  obtain ⟨b,pb⟩ := bo_exists w (bo_sum_data w (bds_data w ones right)) zero hn
  have ib := bk_total_prefix w (bds_data w ones right)
    (fun _ _ _ hd nd dn => bqr_term w ones fac hr rr ht nt cover hd nd (within_trans w dn nz)) ri pb
  have ai := bk_sum w (bo_sum_data w rest) (bo_sum_data w ones)
    (fun _ _ _ _ _ _ => bk_sum w rest ones (bfs_add w ones ok)) inside ri full
  have ab := (ag_rows w am_refl ib am_refl).mp ai
  have outside := bds_fold w ones right hn pb
  have bv := bk_same w (bl_at_data w ones (bfs_keep w ones (bqr_test w ht nt)) hn) outside scan
  have ha : rc_count Q e o a := by
    refine bsg_late_total w (rc_count Q e o) (fun _ yo => rc_null yo)
      (fun _ _ _ => count_add w) ?_ (bo_inside w) inside
    rintro _ _ _ _ _ (⟨_,ye⟩|⟨_,yo⟩)
    · exact count_move w (count_one w) (am_rev ye)
    exact rc_null yo
  obtain ⟨l,m,le,em,lm⟩ := bds_unit w ones (show BAOnes Q e e e from am_refl) hn full
  obtain ⟨_,u,pu,us⟩ := ba_triangle w (count_one w) (am_one_live w) hn sq em
  exact within_trans w ⟨a,ha,(ag_rows w bv am_refl (am_congr w lm pu le am_refl)).mp
    (an_swap w ab)⟩ us

#print axioms brm_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
