import ParticleTogetherOdd
import ParticleTogetherPull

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A second pullback through the same area turn negates the
    coupling. The gain equation is unchanged under this negation. -/
theorem particle_together_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (square : ∀ x u p, T' x u → T' u p → IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (move : CouplingMove T' Ψ Φ)
    {Θ : X → X → X → Prop} (next : CouplingMove T' Θ Ψ)
    (tr : CoupledTrace Q e o R' S' Φ q) :
    CoupledTrace Q e o R' S' Θ q := by
  have flip (x y a b : X) (xa : Φ x y a) (xb : Θ x y b) : IntrinsicSum Q a b o := by
    obtain ⟨i,xi⟩ := kt.total x
    obtain ⟨j,yj⟩ := kt.total y
    obtain ⟨p,ip⟩ := kt.total i
    obtain ⟨v,jv⟩ := kt.total j
    exact particle_together_odd w kc lp two three select neg c (square _ _ _ xi ip)
      (square _ _ _ yj jv) xa ((move _ _ _ _ ip jv b).mp ((next _ _ _ _ xi yj b).mp xb))
  intro x y u v p l a b h d xu yv xp yl xa ub ph bh
  obtain ⟨i,xi⟩ := (particle_span w kc two three (c.2.1 x) y).1
  obtain ⟨j,uj⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨k,pk⟩ := (particle_span w kc two three (c.2.1 p) l).1
  obtain ⟨s,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  have gain := tr x y u v p l i j k s xu yv xp yl xi uj pk jk
  have sd := raq_neg_add w (flip _ _ _ _ uj ub) (flip _ _ _ _ pk ph) jk bh
  exact particle_trace_commute w gain (sign_mul w neg (flip _ _ _ _ xi xa)) (sign_mul w neg sd)

#print axioms particle_together_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
