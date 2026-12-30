import BQrGate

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

/-- Read the same unweighted sum of spacings inside the very next
    divisor pass. The remaining scan retains every composite spacing. -/
theorem bqr_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n)
    (part : BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n) o n u)
    (rest : BOScan Q e o (BFsKeep Q o (fun d => ¬ BQrOuter Q e o t d) (BKAt Q e o G n)) o n v)
    (full : BOTotal Q e o (BODiv Q e o G) n x) : IntrinsicSum Q u v x := by
  have ok := bqr_test w ht nt
  have raw := bk_at_data w data hn
  obtain ⟨s,all⟩ := bo_exists w raw (rc_null am_refl) hn
  refine (ag_rows w am_refl am_refl (am_rev (bk_transfer w data hn full all))).mp
    (bk_sum w (bfs_keep w raw (bfs_neg ok)) raw ?_ part rest all)
  rintro d y j k hd nd ⟨a,b,da,db,ab⟩ miss dk
  rcases da with ⟨yes,ae⟩|⟨no,ao⟩
  · have yb := am_congr w ab am_one_left ae am_refl
    exact (ag_rows w (am_rev yb) am_refl am_refl).mp
      (bfs_add w raw ok d b j k hd nd (.inl ⟨yes,db⟩) miss dk)
  exact bfs_add w raw ok d y j k hd nd (.inr ⟨no,(am_zero w ab).mpr (.inl ao)⟩) miss dk

#print axioms bqr_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
