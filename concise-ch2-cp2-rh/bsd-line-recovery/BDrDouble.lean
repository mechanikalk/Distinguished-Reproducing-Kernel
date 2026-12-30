import BDrGap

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The scalar parallelogram calculation on the original sum and product. -/
theorem bdr_double (w : rw_marked Q e o f M D P)
    (yy : am_mul Q e o y y c) (vv : am_mul Q e o v v d)
    (yv : IntrinsicSum Q y v q) (yp : IntrinsicSum Q y p v)
    (qq : am_mul Q e o q q j) (pp : am_mul Q e o p p i)
    (dc : IntrinsicSum Q d c l) (ll : IntrinsicSum Q l l n) : IntrinsicSum Q j i n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ry := ad_axis w yy
  have rv := ad_axis w vv
  obtain ⟨x,vy,_⟩ := am_total w rv y
  obtain ⟨a,ya,_⟩ := am_total w ry p
  obtain ⟨b,vb,_⟩ := am_total w rv p
  obtain ⟨u,yu,_⟩ := am_total w ry q
  obtain ⟨t,vt,_⟩ := am_total w rv q
  obtain ⟨m,xx⟩ := plus x x
  obtain ⟨r,xa⟩ := plus x a
  have yx := aq_comm w vy ry
  have ut := ad_right w grp yv yu vt qq
  have lj := bp_grid w (ag_distrib w (an_swap w yv) vv vy vt)
    (ag_distrib w yv yy yx yu) (an_swap w ut) dc xx
  have ai := ad_right w grp yp ya pp vb
  have ri := defect_assoc w xa ai (ag_distrib w yp vy vb vv)
  have rc := defect_assoc w xa (an_swap w (ag_distrib w yp yy ya yx)) xx
  exact defect_assoc w lj (bp_swap w ri dc rc) ll

#print axioms bdr_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
