import BYlPacket
import BSmOuter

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

/-- The comparison fixes v uniquely, including at the original depth. -/
theorem byl_value (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    ∃ v, BYlValue Q e o G n r v ∧ ∀ y, BYlValue Q e o G n r y → SameRow Q v y := by
  obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨u,_,part,_⟩ := byl_packet w data hr rr hn nz
  have row := bo_sum_data w data
  obtain ⟨x,full⟩ := bo_exists w row (rc_null am_refl) hn
  have grp := an_group w
  obtain ⟨v,uv⟩ := grp.reversible.onto u x
  refine ⟨v,?_,fun y value => grp.cancel uv (an_swap w (value u x part full)) am_refl⟩
  intro a b right left
  exact (ag_rows w am_refl (byl_same w data hr rr hn nz part right)
    (bk_same w row full left)).mp (an_swap w uv)

/-- On a successor, the value uses only the original spacings with
    all prime divisors through the cutoff. No next-layer reading is needed. -/
theorem byl_inside (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    BYlValue Q e o (BODiv Q e o G) n r v ↔
      BOScan Q e o (BFsKeep Q o
        (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
        (BKAt Q e o G n)) o n v := by
  obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  have left := bfs_keep w (bk_at_data w data hn) (bsm_test w hr)
  have give : ∀ y, BOScan Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
      (BKAt Q e o G n)) o n y → BYlValue Q e o (BODiv Q e o G) n r y :=
    fun _ read _ _ => bsm_transfer w data hr rr hn nz read
  refine ⟨?_,give v⟩
  intro value
  obtain ⟨y,read⟩ := bo_exists w left (rc_null am_refl) hn
  obtain ⟨_,_,only⟩ := byl_value w (bo_repeat_data w data) hn cut
  have yv := am_trans (am_rev (only y (give y read))) (only v value)
  rcases bo_cases read with ⟨no,yo⟩|⟨a,b,ha,old,step,(⟨hit,t,term,add⟩|⟨miss,by'⟩)⟩
  · exact bo_start no (am_trans (am_rev yv) yo)
  · exact bo_next ha old step (.inl ⟨hit,t,term,(ag_rows w am_refl am_refl yv).mp add⟩)
  exact bo_next ha old step (.inr ⟨miss,am_trans by' yv⟩)

#print axioms byl_value
#print axioms byl_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
