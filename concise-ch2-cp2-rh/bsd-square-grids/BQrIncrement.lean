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

/-- At a fresh prime the coefficient increases by the depth. The
    same signed cofactor total multiplies both pieces of this sum. -/
theorem bqr_entry (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (base : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) F) n d x)
    (step : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n d y)
    (full : BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n d u)
    (iy : am_mul Q e o i y v) : IntrinsicSum Q x v u := by
  obtain ⟨a,b,da,db,ab⟩ := base
  obtain ⟨c,l,dc,dl,cl⟩ := step
  obtain ⟨p,q,dp,dq,pq⟩ := full
  rcases da with ⟨hit,fa⟩|⟨miss,ao⟩
  · have ce := (dc.resolve_right (fun bad => bad.1 hit)).2
    have gp := (dp.resolve_right (fun bad => bad.1 hit)).2
    have hp := bqr_prime w hr rr cover hd nd (within_trans w dn nz) hit
    have data := bk_at_data w (bo_layer w src path).2 hn
    have yq := am_congr w cl am_one_left ce (data.2.2 d d l q hd nd am_refl dl dq)
    exact ad_right w (an_group w) (bo_prime w src one path hp fa gp)
      (am_move w ab am_refl (data.2.2 d d b q hd nd am_refl db dq) am_refl)
      (am_move w iy am_refl yq am_refl) pq
  have co := (dc.resolve_left (fun bad => miss bad.1)).2
  have po := (dp.resolve_left (fun bad => miss bad.1)).2
  have yo := (am_zero w cl).mpr (.inl co)
  exact (rc_add_zero w ((am_zero w iy).mpr (.inr yo))).mpr
    (am_trans ((am_zero w ab).mpr (.inl ao)) (am_rev ((am_zero w pq).mpr (.inl po))))

/-- A single signed sum, with unit coefficient at each surviving
    spacing, measures the whole multiplicity contribution. -/
theorem bqr_increment (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (full : BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) G) n) o n u) :
    ∃ x y v, BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) F) n) o n x ∧
      BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n) o n y ∧
      am_mul Q e o i y v ∧ IntrinsicSum Q x v u := by
  obtain ⟨hi,data⟩ := bo_layer w src path
  have ok := bqr_test w ht nt
  have mid := bl_at_data w data (bfs_keep w (ba_ones w) ok) hn
  have out := bl_at_data w data (bfs_keep w data ok) hn
  obtain ⟨x,base⟩ := bo_exists w (bl_at_data w data (bfs_keep w src ok) hn) (rc_null am_refl) hn
  obtain ⟨y,step⟩ := bo_exists w mid (rc_null am_refl) hn
  obtain ⟨v,iy,_⟩ := am_total w (cd_axis w hi) y
  exact ⟨x,y,v,base,step,iy,bqr_sum w mid out hi
    (fun _ _ _ _ _ => bqr_entry w src one path hr rr cover hn nz) base step full iy⟩

#print axioms bqr_entry
#print axioms bqr_increment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
