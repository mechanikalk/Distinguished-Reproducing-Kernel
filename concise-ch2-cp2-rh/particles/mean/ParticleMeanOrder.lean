import ParticleMeanAction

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

/-- Transport uniqueness of one product scale through any
    rescaling by v with v j = 1. Both directions are needed. -/
theorem particle_mean_change (w : rw_marked Q e o f M D₀ P)
    (vj : am_mul Q e o v j e) (sv : am_mul Q e o s v u)
    (H' I' J' : X → X → Prop) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ b, Aligned Q e b → ¬ SameRow Q b o →
      (returns b (scale v H') (scale v I') (scale v J') ↔ SameRow Q b s)) →
    ∀ q, Aligned Q e q → ¬ SameRow Q q o → (returns q H' I' J' ↔ SameRow Q q u) := by
  intro scale returns old q rq nq
  have nv : ¬ SameRow Q v o := fun h => am_one_live w ((am_zero w vj).mpr (.inl h))
  have nj : ¬ SameRow Q j o := fun h => am_one_live w ((am_zero w vj).mpr (.inr h))
  obtain ⟨b,qj,_⟩ := am_total w rq j
  have rb := am_closed w qj (ad_axis w (am_reverse w vj))
  have nb : ¬ SameRow Q b o := fun h => ((am_zero w qj).mp h).elim nq nj
  have bv := am_compose w qj (am_reverse w vj) (am_one_right w rq)
  have eq : SameRow Q b s ↔ SameRow Q q u :=
    ⟨fun h => am_congr w bv sv h am_refl,
     fun h => particle_action_cancel w nv (am_move w bv am_refl am_refl h) sv⟩
  have rep := particle_mean_scale w (ad_axis w vj) bv
  have moved := particle_mean_order (Q:=Q) (e:=e) (o:=o) (f:=f) (rep H') (rep I') (rep J')
  exact moved.symm.trans ((old b rb nb).trans eq)

/-- A product at multiplier one is precisely the original product. -/
theorem particle_mean_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    returns e H' I' J' ↔
    (∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p) := by
  intro returns
  exact particle_mean_order (particle_mean_identity w kc ph) (particle_mean_identity w kc pi)
    (particle_mean_identity w kc pj)

#print axioms particle_mean_change
#print axioms particle_mean_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
