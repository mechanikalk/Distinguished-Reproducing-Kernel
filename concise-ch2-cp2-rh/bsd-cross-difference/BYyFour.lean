import BYyChange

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At one endpoint the two separate changes add to the unmarked
    change, and the union leaves exactly the shared multiplicity. -/
def BYyFour (Q : X → X → Prop) (e o A B p k : X)
    (F R G H : X → X → Prop) (q : X) : Prop :=
  ∀ n a b c d t y m, rc_count Q e o n → ¬ SameRow Q n o →
    BYyChange Q e o A B p k (fun _ _ => False) G H n a →
    BYyChange Q e o A B p k F G H n b →
    BYyChange Q e o A B p k R G H n c →
    BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H n d →
    IntrinsicSum Q b c t → BKAt Q e o G n p y → am_mul Q e o q y m →
    SameRow Q a t ∧ SameRow Q d m

theorem byy_four (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (sum : IntrinsicSum Q i j k)
    (empty : BYyCopies Q e o A B p k (fun _ _ => False) G H k)
    (left : BYyCopies Q e o A B p k F G H j)
    (right : BYyCopies Q e o A B p k R G H i)
    (both : BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H q) :
    BYyFour Q e o A B p k F R G H q := by
  intro n a b c d t y m hn nn ca cb cc cd bc atp qm
  have totals := bo_sum_data w (bo_sum_data w (bk_stride w data hp.1 hp.2.1))
  have scaled : ∀ S l v, BYyCopies Q e o A B p k S G H l →
      BYyChange Q e o A B p k S G H n v → am_mul Q e o l y v := by
    intro S l v copies change
    obtain ⟨z,hit,lz⟩ := (copies n v hn nn).mp change
    exact am_move w lz am_refl (totals.2.2 n n z y hn nn am_refl hit atp) am_refl
  have grp := an_group w
  have total := ad_right w grp (an_swap w sum)
    (scaled F j b left cb) (scaled R i c right cc) (scaled _ k a empty ca)
  exact ⟨grp.single total bc,am_congr w (scaled _ q d both cd) qm am_refl am_refl⟩

#print axioms BYyFour
#print axioms byy_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
