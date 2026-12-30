import BYvModel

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

/-- For any requested c the same column contains a value y with
    y + c b^j strictly negative. The base b will be two. -/
def BYwRed (Q : X → X → Prop) (e o b p : X) (G : X → X → Prop) : Prop :=
  ∀ c, rc_count Q e o c →
    ∃ j a v y z u, rpow_at Q e o p j a ∧ rpow_at Q e o b j v ∧ G a y ∧
      am_mul Q e o c v z ∧ IntrinsicSum Q y z u ∧ Smaller Q e o u o

theorem byw_red (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (strong : BYwRed Q e o b p G) : BSpRed Q e o G p := by
  obtain ⟨j,a,v,y,z,u,pa,_,ay,oz,yz,neg⟩ := strong o (rc_null am_refl)
  have yu := (rc_add_zero w ((am_zero w oz).mpr (.inl am_refl))).mp yz
  obtain ⟨d,hd,nd,ud⟩ := neg
  have bad : Smaller Q e o y o := ⟨d,hd,nd,(ag_rows w yu am_refl am_refl).mpr ud⟩
  refine ⟨j,a,y,pa,?_,ay,bad⟩
  intro jo
  rcases rpow_cases pa with ⟨_,ae⟩|⟨i,t,it,ij,_⟩
  · have ey := data.2.2 e a e y (count_one w) (am_one_live w) (am_rev ae) unit ay
    exact read_no_back w bad ⟨y,count_move w (count_one w) ey,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩
  exact roc_live w (rpow_count it) ij jo

#print axioms BYwRed
#print axioms byw_red
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
