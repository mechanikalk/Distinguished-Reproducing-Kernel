import BXzBase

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

/-- Test the transformation of the original signed discrepancy
    at one pair, before taking either a zero test or a tally. -/
def BXzTest (Q : X → X → Prop) (e o A B E J a b d x y : X) : Prop :=
  ∀ z u v t, am_mul Q e o a x u → am_mul Q e o b y v →
    am_mul Q e o d z t → BUError Q e o A B x y z → BUError Q e o E J u v t

theorem bxz_axis (w : rw_marked Q e o f M D P) (hA : Aligned Q e A)
    (yy : am_mul Q e o y y s) (sz : IntrinsicSum Q s z B) : BUError Q e o A B o y z := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := am_zero_right w (show Aligned Q e o from cd_axis w (rc_null am_refl))
  exact ⟨o,o,o,B,s,⟨o,oo,oo⟩,am_zero_right w hA,(zero o).1,(zero B).1,yy,sz⟩

/-- The origin and one transverse reading fix both the new constant
    and the square of the vertical multiplier. -/
theorem bxz_vertical (w : rw_marked Q e o f M D P)
    (hA : Aligned Q e A) (hE : Aligned Q e E)
    (ha : Aligned Q e a) (hb : Aligned Q e b) (hd : Aligned Q e d)
    (base : BXzTest Q e o A B E J a b d o o)
    (vert : BXzTest Q e o A B E J a b d o e) :
    am_mul Q e o d B J ∧ am_mul Q e o b b d := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have oo := am_zero_right w (show Aligned Q e o from cd_axis w (rc_null am_refl))
  have ao := am_zero_right w ha
  obtain ⟨t,dt,_⟩ := am_total w hd B
  have first := base B o o t ao (am_zero_right w hb) dt (bxz_axis w hA oo (zero B).1)
  have eq := bu_error_unique w first (bxz_axis w hE oo (zero J).1) am_refl am_refl
  have dB := am_move w dt am_refl am_refl eq
  obtain ⟨x,ex⟩ := grp.reversible.onto e B
  obtain ⟨u,dx,_⟩ := am_total w hd x
  obtain ⟨s,bb,_⟩ := am_total w hb b
  obtain ⟨v,sv⟩ := grp.reversible.onto s J
  have du := ag_distrib w ex (am_one_right w hd) dx dB
  have second := vert x o b u ao (am_one_right w hb) dx (bxz_axis w hA am_one_left ex)
  have uv := bu_error_unique w second (bxz_axis w hE bb sv) am_refl am_refl
  have sd := grp.cancel (an_swap w sv) ((ag_rows w uv am_refl am_refl).mp (an_swap w du)) am_refl
  exact ⟨dB,am_move w bb am_refl am_refl sd⟩

#print axioms BXzTest
#print axioms bxz_axis
#print axioms bxz_vertical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
