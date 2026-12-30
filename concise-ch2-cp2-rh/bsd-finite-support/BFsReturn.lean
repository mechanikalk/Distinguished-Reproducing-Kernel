import BFsPrefix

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

/-- Simultaneous restrictions on the very same original layer.
    Removing a fixed finite prime support after the passes preserves
    both readings. Removing it before further passes preserves the
    old prime readings and separates off their entire increment.
    The two growth tests for the pieces need not follow from the
    growth test for their sum. The rank equality is still open. -/
def BFsResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BNpResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔
      ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ b, rc_count Q e o b ∧
          ∀ n t x y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
            rc_count Q e o t → ¬ SameRow Q t o → BACovers Q e o n t →
            BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x →
            am_mul Q e o m x y → am_mul Q e o n n z → Box Q e o y z) ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    (∀ j, BOFades Q e o (BFsKeep Q o (BFsInside Q e o t) G) j ↔ SameRow Q j o) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔
      BOThin Q e o (BFsKeep Q o (fun n => ¬ BFsInside Q e o t n) G)) ∧
    (BUIndependent Q e o A B i ↔
      ∃ p C F, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        BGdTest Q e o f K L A B p
          (BOTotal Q e o (BFsKeep Q o (fun n => ¬ BFsInside Q e o t n) G)) C F) ∧
    ∀ j H, BORepeat Q e o G j H →
      ∃ V W, BORepeat Q e o (BFsKeep Q o (BFsInside Q e o t) G) j V ∧
        BORepeat Q e o (BFsKeep Q o (fun n => ¬ BFsInside Q e o t n) G) j W ∧
        (∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
          V n x → W n y → H n z → IntrinsicSum Q x y z) ∧
        (∀ n x y z, BOTotal Q e o V n x → BOTotal Q e o W n y → BOTotal Q e o H n z →
          IntrinsicSum Q x y z) ∧
        (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
          BGdJump Q e o (BOTotal Q e o V) p j ∧
          ∀ x y, G p x → W p y → SameRow Q x y) ∧
        (BUIndependent Q e o A B i ↔
          ∃ p C F, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o W) C F) ∧
        (BOThin Q e o V ↔ SameRow Q j o) ∧
        (BOThin Q e o H → (BOThin Q e o W ↔ SameRow Q j o))

theorem bfs_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BFsResult Q e o K L := by
  refine ⟨bnp_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have read := bfs_thin w src path
  refine ⟨read.trans (bfs_uniform w data),?_⟩
  intro t ht nt
  have ok := bfs_inside w ht
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  have order := bfs_order w hA hB mask path ht nt
  have small := (bcr_zero w left).mp ((order o).mpr am_refl)
  refine ⟨order,read.trans (bfs_split w data ok left right small),
    bfs_rank w sol ee kc lc hA hB mask nh path ht nt right
      (fun _ hp pt _ _ => bfs_fresh w data hp pt),?_⟩
  intro j H later
  obtain ⟨V,W,vpath,wpath,rel⟩ := bfs_sum w left right (bfs_add w data ok) later
  have vdata := (bo_layer w left vpath).2
  have wdata := (bo_layer w right wpath).2
  have both := bfs_totals w vdata wdata (bo_layer w data later).2 rel
  have prime := fun p (hp : CountPrime Q e o p) => bfs_prime w data one ht later vpath rel hp
  have level := (bfs_thin w left vpath).symm.trans (order j)
  exact ⟨V,W,vpath,wpath,rel,both.1,prime,
    bfs_rank w sol ee kc lc hA hB mask nh path ht nt wdata (fun p hp pt => (prime p hp pt).2),
    level,fun thin => (both.2 thin).trans level⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bfs_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BFsResult Q e o K L ∧ hs_member K L (BFsResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bfs_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BFsResult
#print axioms bfs_result
#print axioms bfs_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
