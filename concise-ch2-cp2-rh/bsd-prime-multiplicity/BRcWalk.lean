import BRcScan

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
variable {E₀ : X → Prop}

/-- At a repeated prime the two earlier readings have supports pu
    and u. Walk them through the same number of divisor passes. -/
theorem brc_walk (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (hu : rc_count Q e o u)
    (pu : am_mul Q e o p u v) (pv : am_mul Q e o p v r)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o r) (BUCoeff Q e o A B h)) i F) :
    ∃ G H, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i G ∧
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        F n x → BKStride Q e o G p n y → BKStride Q e o (BKStride Q e o H p) p n z →
          BEEq Q e o p a x y z o := by
  have src := bu_data w (bu_law w hA hB hh)
  have mid := bfs_keep w src (bic_test w (count_mul w hp.1 hu pu))
  have out := bfs_keep w src (bic_test w hu)
  refine more (fun i F => ∃ G H, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i G ∧
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        F n x → BKStride Q e o G p n y → BKStride Q e o (BKStride Q e o H p) p n z →
          BEEq Q e o p a x y z o)
    (fun _ jo => ⟨_,_,bo_begin jo,bo_begin jo,brc_column w hA hB hh hp keep pa hu pu pv⟩) ?_
  rintro _ _ J ⟨G,H,left,right,rel⟩ step
  exact ⟨_,_,bo_more left step,bo_more right step,brc_pass (F:=J) w
    (bo_layer w mid left).2 (bo_layer w out right).2 hp.1 hp.2.1 (src.2.1 p a hp.1 hp.2.1 pa) rel⟩

#print axioms brc_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
