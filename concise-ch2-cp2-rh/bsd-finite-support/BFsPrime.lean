import BFsGrid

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

/-- The unit belongs to every fixed support. At a fresh prime it
    contributes once at each pass. The other part therefore retains
    exactly the old prime reading through every further pass. -/
theorem bfs_prime (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (one : G e e)
    (ht : rc_count Q e o t) (later : BORepeat Q e o G j H)
    (vpath : BORepeat Q e o (BFsKeep Q o (BFsInside Q e o t) G) j V)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      V n x → W n y → H n z → IntrinsicSum Q x y z)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p t) :
    BGdJump Q e o (BOTotal Q e o V) p j ∧
      ∀ x y, G p x → W p y → SameRow Q x y := by
  have inside : BFsInside Q e o t e := fun q hq qe =>
    (bsp_avoid_unit w e q hq qe qe).elim
  have no : ¬ BFsInside Q e o t p := fun hit => miss (hit p hp (cd_self w hp.1))
  have left := bfs_keep w src (bfs_inside w ht)
  have data := (bo_layer w left vpath).2
  obtain ⟨a,va⟩ := data.1 p hp.1 hp.2.1
  have ja := (rc_add_zero w am_refl).mp (an_swap w
    (bo_prime w left (.inl ⟨inside,one⟩) vpath hp (.inr ⟨no,am_refl⟩) va))
  refine ⟨(bgd_jump w data hp va).mpr (am_rev ja),?_⟩
  intro x y gx wy
  obtain ⟨b,hb⟩ := (bo_layer w src later).2.1 p hp.1 hp.2.1
  exact (an_group w).cancel (an_swap w (bo_prime w src one later hp gx hb))
    ((ag_rows w (am_rev ja) am_refl am_refl).mp
      (rel p a y b hp.1 hp.2.1 va wy hb)) am_refl

/-- No selection of a presentation of a layer affects the bound. -/
theorem bfs_thin (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (path : BORepeat Q e o G i H) :
    BOFades Q e o G i ↔ BOThin Q e o H :=
  bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl) path am_refl

#print axioms bfs_prime
#print axioms bfs_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
