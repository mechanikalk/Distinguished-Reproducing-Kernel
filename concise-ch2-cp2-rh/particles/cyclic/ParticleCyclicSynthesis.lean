import ParticleCyclicRecover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Prescribe the three responses independently using the three unit
    readings. The original table is recovered on all points. -/
theorem particle_cyclic_synthesis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J' := by
  intro a b c ra rb rc H'
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  obtain ⟨mul,add⟩ := (particle_power_space w kc lp r).2.1
  have ph : PowerSpace Q e o K r H' :=
    add _ _ (mul a _ ra pu) (add _ _ (mul b _ rb pv) (mul c _ rc pw))
  have ax : H' x a := ⟨a,o,⟨e,ux,am_one_right w ra⟩,
    ⟨o,o,⟨o,vx,am_zero_right w rb⟩,⟨o,wx,am_zero_right w rc⟩,oo⟩,(zero a).2⟩
  have by' : H' y b := ⟨o,b,⟨o,uy,am_zero_right w ra⟩,
    ⟨b,o,⟨e,vy,am_one_right w rb⟩,⟨o,wy,am_zero_right w rc⟩,(zero b).2⟩,(zero b).1⟩
  have cz : H' z c := ⟨o,c,⟨o,uz,am_zero_right w ra⟩,
    ⟨o,c,⟨o,vz,am_zero_right w rb⟩,⟨e,wz,am_one_right w rc⟩,(zero c).1⟩,(zero c).1⟩
  exact ⟨ph,ax,by',cz,fun J' pj => unique H' J' a b c ph pj ax by' cz⟩

/-- The invariant mixed product is exactly the sum, with coefficient
    one for each of the three sections. -/
theorem particle_cyclic_total (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have add := (particle_power_space w kc lp r).2.1.2
  exact unique _ _ e e e (add _ _ pu (add _ _ pv pw)) pb
    ⟨e,o,ux,⟨o,o,vx,wx,(zero o).1⟩,(zero e).2⟩
    ⟨o,e,uy,⟨e,o,vy,wy,(zero e).2⟩,(zero e).1⟩
    ⟨o,e,uz,⟨o,e,vz,wz,(zero e).1⟩,(zero e).1⟩ bx by' bz

/-- In this frame all three sections are pairwise distinct, even up to
    multiplication by an arbitrary scalar. -/
theorem particle_cyclic_apart (w : rw_marked Q e o f M D₀ P)
    (hz : H' x o) (iz : I' x e) : ¬ ∃ a, SectionRatio Q e o H' I' a := by
  rintro ⟨a,ratio⟩
  have oe := ratio x o e hz iz
  exact am_one_live w (am_congr w oe (am_zero_right w (ad_axis w oe)) am_refl am_refl)

#print axioms particle_cyclic_synthesis
#print axioms particle_cyclic_total
#print axioms particle_cyclic_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
