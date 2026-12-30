import BYzShift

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

/-- One fixed precision and one fixed exclusion suffice to bound
    every original total by a single radius. The moving prime does
    not need to leave a large quotient at any endpoint. -/
theorem byz_pick_start (w : rw_marked Q e o f M D P)
    (hB : Whole Q e o B) (mask : BUMask Q e o o B h)
    (path : BORepeat Q e o (BUCoeff Q e o o B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o o B h d s t)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k j)
    (hq : rc_count Q e o q)
    (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o q n → BMvPick Q e o o B h i t e j n) :
    ∃ r, rc_count Q e o r ∧ ∀ n x, rc_count Q e o n →
      BOTotal Q e o G n x → BEBox Q e o k r n x := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have data := (bo_layer w (bu_reading w ho hB mask).1 path).2
  obtain ⟨b,hb,early⟩ := be_prefix w data hk hq
  obtain ⟨r,br⟩ := (an_group w).reversible.toProbeSum.total b e
  have hr := rc_succ hb br
  refine ⟨r,hr,?_⟩
  intro n x hn orig
  refine row_count_descent w (fun a => ∀ u, BOTotal Q e o G a u →
    BEBox Q e o k r a u) ?_ hn x orig
  intro a ha ih u read
  rcases hs_row_cases w a o with ao|na
  · exact be_blank w hk hr ao read
  obtain ⟨c,hc,ac|qc⟩ := rc_distance w ha hq
  · exact be_more w ha ⟨e,count_one w,br⟩ (early a u ha na ⟨c,hc,ac⟩ read)
  exact bmv_hold w ho hB mask path hd de gap hk hr (roc_live w hb br) sk ha na
    (fun m y hm lt => ih m hm lt y) (late a ha na ⟨c,hc,qc⟩) read

#print axioms byz_pick_start

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
