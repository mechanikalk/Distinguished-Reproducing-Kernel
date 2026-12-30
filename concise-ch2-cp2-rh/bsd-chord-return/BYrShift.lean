import BYrSign
import BYrSlope
import BYrProduct
import BYrOrd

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

/-- Move two entries of a chord through opposite ordinates at r.
    The remaining position and the two outputs still form a line.
    A triple repetition on the left needs the actual contact equation. -/
theorem byr_shift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BCuChord Q e o A B x u y v z t m d)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (right : BCuChord Q e o A B r σ z t k l b q)
    (opp : IntrinsicSum Q ρ σ o) (nz : ¬ SameRow Q r z)
    (proper : ¬ SameRow Q y z ∨ ¬ SameRow Q x y)
    (nontriv : ¬ SameRow Q r y ∨ ¬ SameRow Q r i ∨
      ∃ h p, BCuQuot Q e o A r r h ∧ IntrinsicSum Q ρ ρ p ∧ am_mul Q e o a p h) :
    BULine Q e o A B x i k := by
  have grp := an_group w
  obtain ⟨h,mh⟩ := grp.reversible.onto m a
  obtain ⟨g,mg⟩ := grp.reversible.onto m b
  obtain ⟨ξ,rX⟩ := grp.reversible.onto r x
  have prod := byr_product w hA hB line left right opp nz proper nontriv mh mg rX
  obtain ⟨n,ag⟩ := grp.reversible.toProbeSum.total a g
  have bh := bp_swap w mh ag mg
  have rg := zr_sub w right.2.2.2.1 line.2.2.2.1 mg
  have rn := zr_add w left.2.2.2.1 rg ag
  obtain ⟨ν,un⟩ := grp.reversible.onto u o
  have pt := bcu_reverse w line.1 un
  obtain ⟨α,nx,_⟩ := am_total w (zr_axis w rn) x
  obtain ⟨δ,ad⟩ := grp.reversible.onto α ν
  have rd := zr_sub w pt.2.1 (zr_mul w rn pt.1 nx) ad
  have base : BPLineAt Q e o o n δ x ν :=
    ⟨x,α,(grp.reversible.toProbeSum.zero (ra_origin w) x).2,nx,ad⟩
  have li := byr_ord w line left right opp mh mg rX prod ag un base
  have lk := byr_ord w (byr_turn w line) right left (an_swap w opp) mg mh rX
    (aq_comm w prod (zr_axis w rg)) bh un base
  obtain ⟨s,t,xi,sk,nn⟩ := byr_slope w line left right mh mg rX prod ag
  exact ⟨n,δ,s,t,rn,rd,bcu_on w pt base,bcu_on w left.2.2.1 li,
    bcu_on w right.2.2.1 lk,xi,sk,nn⟩

#print axioms byr_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
