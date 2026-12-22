import ParticleDiagonalReturn
import ThermalPairShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The phases whose sum and product both return the unit are conjugate
    critical readings. They are distinct, and interchanging the two
    accounts for every other solution, up to agreement of rows. -/
theorem particle_factor_six (w : rw_marked Q e o f M D₀ P)
    (pair : SixthPair Q e o a b) :
    am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧
      (¬ SameRow Q a b) ∧ ∀ c d, SixthPair Q e o c d →
        (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a) := by
  have g := an_group w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  have na : ¬ SameRow Q a o := fun z => am_one_live w ((am_zero w pair.2.2).mpr (.inl z))
  obtain ⟨_,star,mul⟩ := sixth_norm w (z:=a) ⟨n,sixth_cube w pair neg,sign_unit w neg⟩
  have ab := am_star_move w star am_refl ((am_cancel w na mul pair.2.2).mpr am_refl)
  have apart : ∀ u v, SixthPair Q e o u v → ¬ SameRow Q u v := by
    intro u v h uv
    have uu := am_move w h.2.2 am_refl (am_rev uv) am_refl
    rcases an_order_two w uu with eu|eu
    · have vo := g.cancel h.2.1 (g.reversible.toProbeSum.zero (ra_origin w) u).2 eu
      exact am_one_live w ((am_zero w h.2.2).mpr (.inr vo))
    obtain ⟨k,ee⟩ := g.reversible.toProbeSum.total e e
    have sum := (ag_rows w am_refl (am_rev uv) am_refl).mp h.2.1
    exact roc_live w (rc_succ (count_one w) ee) (raq_neg_add w eu eu ee sum) am_refl
  refine ⟨ab,⟨b,ab,pair.2.1⟩,⟨a,am_star_rev w ab,an_swap w pair.2.1⟩,apart a b pair,?_⟩
  intro c d other
  rcases sixth_odd w pair neg (sixth_cube w other neg) with cn|ca|cb
  · have ec := (ag_rows w am_refl (am_rev cn) am_refl).mp neg
    have nc : ¬ SameRow Q c o := fun z => am_one_live w ((am_zero w other.2.2).mpr (.inl z))
    exact False.elim (apart c d other ((am_cancel w nc (sign_unit w ec) other.2.2).mpr am_refl))
  · exact .inl ⟨ca,g.cancel ((ag_rows w ca am_refl am_refl).mp other.2.1) pair.2.1 am_refl⟩
  exact .inr ⟨cb,g.cancel ((ag_rows w cb am_refl am_refl).mp other.2.1) (an_swap w pair.2.1) am_refl⟩

#print axioms particle_factor_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
