import RHBasisScalar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- Apply two multipliers in the opposite order. -/
theorem basis_cross (w : rw_marked Q e o f M D P)
    (ux : am_mul Q e o u x y) (ax : am_mul Q e o α x ρ)
    (ur : am_mul Q e o u ρ σ) : am_mul Q e o α y σ := by
  obtain ⟨_,ua,_⟩ := am_total w (ad_axis w ux) α
  exact contact_path w (aq_comm w ua (ad_axis w ax)) ux (am_compose w ua ax ur)

/-- If the three new rows are negatives of the comparison rows,
    A+C=B+D implies that the first and third new rows plus D
    give the middle new row. -/
theorem basis_negatives (w : rw_marked Q e o f M D P)
    (xa : IntrinsicSum Q x a o) (yb : IntrinsicSum Q y b o) (zc : IntrinsicSum Q z c o)
    (ac : IntrinsicSum Q a c r) (bd : IntrinsicSum Q b d r)
    (xz : IntrinsicSum Q x z i) (it : IntrinsicSum Q i d t) : SameRow Q t y := by
  have g := an_group w
  have ir := raq_medial w xa zc xz ac (g.reversible.toProbeSum.zero g.origin o).1
  exact g.cancel (an_swap w (defect_assoc w it (an_swap w bd) ir)) (an_swap w yb) am_refl

/-- Transfer the scalar identity to the three scaled coefficients.
    The sole cancellation is by u, independent of any band values. -/
theorem basis_cancel {a₁ b₁ p₁ x₁ y₁ z₁ : X}
    (w : rw_marked Q e o f M D P) (nu : ¬ SameRow Q u o)
    (ux : am_mul Q e o u x x₁) (uy : am_mul Q e o u y y₁) (uz : am_mul Q e o u z z₁)
    (ac : am_mul Q e o a c a₁) (bc : am_mul Q e o b c b₁) (pc : am_mul Q e o p c p₁)
    (neg : IntrinsicSum Q x₁ a₁ o ∧ IntrinsicSum Q y₁ b₁ o ∧ IntrinsicSum Q z₁ p₁ o)
    (aa : am_mul Q e o α a i) (bb : am_mul Q e o β b j) (cp : am_mul Q e o γ p k)
    (du : am_mul Q e o δ u l) (ik : IntrinsicSum Q i k m) (jl : IntrinsicSum Q j l m)
    (ax : am_mul Q e o α x ρ) (by' : am_mul Q e o β y σ)
    (cz : am_mul Q e o γ z τ) (dc : am_mul Q e o δ c ε)
    (rt : IntrinsicSum Q ρ τ θ) : IntrinsicSum Q θ ε σ := by
  have group := an_group w
  have ru := ad_axis w ux
  have scale := am_total w ru
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  have rc := ad_axis w cp
  obtain ⟨v,tv⟩ := group.reversible.toProbeSum.total θ ε
  obtain ⟨_,ur,_⟩ := scale ρ
  obtain ⟨_,us,_⟩ := scale σ
  obtain ⟨_,ut,_⟩ := scale τ
  obtain ⟨_,ue,_⟩ := scale ε
  obtain ⟨_,uh,_⟩ := scale θ
  obtain ⟨_,uv,_⟩ := scale v
  obtain ⟨_,ar,_⟩ := am_total w ra a₁
  obtain ⟨_,br,_⟩ := am_total w rb b₁
  obtain ⟨_,cr,_⟩ := am_total w rc p₁
  have ic := am_compose w aa ac ar
  have jc := am_compose w bb bc br
  have kc := am_compose w cp pc cr
  have lc := am_compose w (aq_comm w du ru) dc ue
  obtain ⟨_,mc,_⟩ := am_total w (an_sum_axis w (ad_axis w ic) (ad_axis w kc) ik) c
  have vs := basis_negatives w
    (ag_distrib w neg.1 (basis_cross w ux ax ur) ar (am_zero_right w ra))
    (ag_distrib w neg.2.1 (basis_cross w uy by' us) br (am_zero_right w rb))
    (ag_distrib w neg.2.2 (basis_cross w uz cz ut) cr (am_zero_right w rc))
    (ad_right w group ik ic kc mc) (ad_right w group jl jc lc mc)
    (ag_distrib w rt ur ut uh) (ag_distrib w tv uh ue uv)
  exact (ag_rows w am_refl am_refl ((am_cancel w nu uv us).mpr vs)).mp tv

#print axioms basis_cross
#print axioms basis_negatives
#print axioms basis_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
