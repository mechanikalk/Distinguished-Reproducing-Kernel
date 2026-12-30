import BYdLoss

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

/-- At any nonzero stride total, the two readings recover the
    exact number of lost cells. A proposed count must use the same
    endpoint, spacing, layer and baseline. -/
theorem byd_count (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (hi : rc_count Q e o ι)
    (first : BARead Q e o A B p (fun _ _ => False) c r)
    (last : BARead Q e o A B p F b s) (bc : IntrinsicSum Q b ι c)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (atp : BKAt Q e o G n p y) (ny : ¬ SameRow Q y o)
    (left : BMvRead Q e o A B p i (fun _ _ => False) G n u)
    (right : BMvRead Q e o A B p i F G n v)
    (jz : am_mul Q e o j y z) :
    IntrinsicSum Q v z u ↔ SameRow Q j ι := by
  obtain ⟨a,ia,_⟩ := am_total w (cd_axis w hi) y
  have va := byd_multiple w data hp hn nn first last bc atp ia left right
  have ry := am_star_axis w (whole_real w
    (bo_signed w (bo_sum_data w (bk_stride w data hp.1 hp.2.1)) atp))
  constructor
  · intro vz
    exact (am_cancel w ny (aq_comm w jz ry) (aq_comm w ia ry)).mpr
      ((an_group w).cancel vz va am_refl)
  intro ji
  exact (ag_rows w am_refl (am_congr w ia jz (am_rev ji) am_refl) am_refl).mp va

#print axioms byd_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
