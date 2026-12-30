import BQrFold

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

/-- At a surviving spacing the original layer and its affine
    weight add to the prime. At the other spacings all three
    contributions vanish. -/
theorem bqr_balance_entry (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (first : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n d x)
    (second : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BLWeight Q e o G)) n d y)
    (both : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BLIndex Q)) n d u) :
    IntrinsicSum Q x y u := by
  obtain ⟨a,b,da,db,ab⟩ := first
  obtain ⟨c,l,dc,dl,cl⟩ := second
  obtain ⟨p,q,dp,dq,pq⟩ := both
  rcases da with ⟨hit,ga⟩|⟨miss,ao⟩
  · have wc := (dc.resolve_right (fun bad => bad.1 hit)).2
    have pd := (dp.resolve_right (fun bad => bad.1 hit)).2
    have prime := bqr_prime w hr rr cover hd nd (within_trans w dn nz) hit
    have line := bl_prime w data one (bl_data w data) (bl_reproduce w data one) prime ga wc
    have act := bk_at_data w data hn
    exact ad_right w (an_group w) line
      (am_move w ab am_refl (act.2.2 d d b q hd nd am_refl db dq) am_refl)
      (am_move w cl am_refl (act.2.2 d d l q hd nd am_refl dl dq) am_refl)
      (am_move w pq (am_rev pd) am_refl am_refl)
  have co := (dc.resolve_left (fun bad => miss bad.1)).2
  have po := (dp.resolve_left (fun bad => miss bad.1)).2
  exact (rc_add_zero w ((am_zero w cl).mpr (.inl co))).mpr
    (am_trans ((am_zero w ab).mpr (.inl ao)) (am_rev ((am_zero w pq).mpr (.inl po))))

/-- The same signed sum that occurs in the full total is exactly the
    difference between the index scan and the affine scan. -/
theorem bqr_balance (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (full : BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n) o n u) :
    ∃ a b, BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t)
        (BLWeight Q e o G)) n) o n a ∧
      BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BLIndex Q)) n) o n b ∧
      IntrinsicSum Q u a b := by
  have ok := bqr_test w ht nt
  have mid := bl_at_data w data (bfs_keep w (bl_data w data) ok) hn
  have out := bl_at_data w data (bfs_keep w (bl_index w) ok) hn
  obtain ⟨a,aff⟩ := bo_exists w mid (rc_null am_refl) hn
  obtain ⟨b,ind⟩ := bo_exists w out (rc_null am_refl) hn
  refine ⟨a,b,aff,ind,bqr_sum w mid out (count_one w) ?_ full aff ind am_one_left⟩
  intro d x y z' v hd nd dn f' g' h' ey
  exact (ag_rows w am_refl (am_rev (am_congr w ey am_one_left am_refl am_refl)) am_refl).mp
    (bqr_balance_entry w data one hr rr cover hn nz hd nd dn f' g' h')

#print axioms bqr_balance_entry
#print axioms bqr_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
