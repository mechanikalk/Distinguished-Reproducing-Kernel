import BFsOrder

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

/-- Apply exactly the same divisor passes to both parts. Every
    mixed index is included, and the sum holds before both scans. -/
theorem bfs_sum (w : rw_marked Q e o f M D P)
    (left : BOData Q e o F) (right : BOData Q e o R)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → R n y → G n z → IntrinsicSum Q x y z)
    (later : BORepeat Q e o G j H) :
    ∃ V W, BORepeat Q e o F j V ∧ BORepeat Q e o R j W ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        V n x → W n y → H n z → IntrinsicSum Q x y z := by
  refine later (fun j H => ∃ V W, BORepeat Q e o F j V ∧ BORepeat Q e o R j W ∧
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      V n x → W n y → H n z → IntrinsicSum Q x y z)
    (fun _ jo => ⟨_,_,bo_begin jo,bo_begin jo,add⟩) ?_
  rintro _ _ _ ⟨V,W,vpath,wpath,rel⟩ step
  exact ⟨_,_,bo_more vpath step,bo_more wpath step,fun _ _ _ _ _ _ =>
    bmo_loss_div w (bo_layer w left vpath).2 (bo_layer w right wpath).2 rel⟩

/-- At every positive index the two signed totals add to the
    observed total. If the sum is thin, so is either part exactly
    when the other is thin. -/
theorem bfs_totals (w : rw_marked Q e o f M D P)
    (left : BOData Q e o V) (right : BOData Q e o W) (data : BOData Q e o H)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      V n x → W n y → H n z → IntrinsicSum Q x y z) :
    (∀ n x y z, BOTotal Q e o V n x → BOTotal Q e o W n y → BOTotal Q e o H n z →
      IntrinsicSum Q x y z) ∧
    (BOThin Q e o H → (BOThin Q e o W ↔ BOThin Q e o V)) :=
  ⟨fun _ _ _ _ => bk_sum (F:=BOScan Q e o V o) w (bo_sum_data w right)
    (bo_sum_data w data) (fun _ _ _ _ _ _ => bk_sum (F:=V) w right data rel),
   fun thin => ⟨fun small => (bin_thin w right left data
     (fun n x y z hn nn wx vy hz => an_swap w (rel n y x z hn nn vy wx hz)) small).mpr thin,
     fun small => (bin_thin w left right data rel small).mpr thin⟩⟩

#print axioms bfs_sum
#print axioms bfs_totals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
