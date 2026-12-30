import BYeHigh
import BOrCells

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

/-- The abscissa is fixed before the prime. Only the choice between
    its two original ordinates may depend on the prime. -/
def BYeColumn (Q : X → X → Prop) (e o A B p m x t : X) : Prop :=
  BYeHigh Q e o m t ∧ (∃ y, BUPoint Q e o A B x y ∧ BVCell Q e o p x y t) ∧
    BQSeen Q e o (BUHit Q e o A B p) m t

theorem bye_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (ny : ¬ SameRow Q y o) :
    BVOutside Q e o (fun p => ∀ m, am_mul Q e o p p m →
      ∃ t, BYeColumn Q e o A B p m x t) := by
  obtain ⟨z,neg⟩ := (an_group w).reversible.onto y o
  have other := bcu_reverse w pt neg
  refine bv_map (bv_join w (ba_cells w pt other)
    (bv_join w (bv_seen w hA hB pt) (bv_seen w hA hB other))) ?_
  rintro p hp ⟨cells,first,second⟩ m pp
  obtain ⟨t,atT,seen⟩ := first m pp
  obtain ⟨s,atS,also⟩ := second m pp
  have diff : ¬ SameRow Q t s := by
    intro ts
    have yz := ((cells t s atT atS).mp ts).2
    obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
    have dbl := (ri_double w two).mpr ((ag_rows w am_refl (am_rev yz) am_refl).mp neg)
    exact ny (((am_zero w dbl).mp am_refl).resolve_left (ri_two_live w two))
  obtain ⟨i,j,a,b,r,it,js,left,right,br,_⟩ := bor_cells w hp neg atT atS diff
  rcases bye_half w pp it js left right br seen.2.2.1 also.2.2.1 with high|high
  · exact ⟨t,high,⟨y,pt,atT⟩,seen⟩
  exact ⟨s,high,⟨z,other,atS⟩,also⟩

#print axioms BYeColumn
#print axioms bye_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
