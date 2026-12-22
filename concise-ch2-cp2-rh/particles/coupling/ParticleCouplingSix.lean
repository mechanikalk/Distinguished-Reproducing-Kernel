import ParticleCouplingCross
import ParticleCouplingThree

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

/-- Agreement of both full rows at the frame recovers all entries. -/
theorem particle_coupling_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (ea : Equivalent (Φ e) (Ψ e)) (fb : Equivalent (Φ f) (Ψ f)) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  intro x y z
  obtain ⟨a,ha⟩ := (particle_span w kc two three (test.2.1 e) y).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three (test.2.1 f) y).1
  obtain ⟨_,_,_,_,uniq⟩ := particle_coupling_two w kc two three a b
    (particle_section_aligned w kc (test.2.1 e) ha) (particle_section_aligned w kc (test.2.1 f) hb)
  have l := uniq _ (((select Φ).mp test).1 y) ha hb
  have r' := uniq _ (((select Ψ).mp other).1 y) ((ea y a).mp ha) ((fb y b).mp hb)
  exact (l x z).symm.trans (r' x z)

/-- Every accepted graph has the displayed expansion on all pairs
    of inputs, with exactly its two frame rows as coefficients. -/
theorem particle_coupling_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) :
    ∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x) := by
  have right := ((select Φ).mp test).2
  obtain ⟨made,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second
    (right e) (right f)
  exact particle_coupling_unique w kc two three select test made
    (fun y z => (ea y z).symm) (fun y z => (fb y z).symm)

/-- The two frame vectors against the three recovered probes are
    independent. Every assignment occurs and fixes the full graph. -/
theorem particle_coupling_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
      ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        Aligned Q e d → Aligned Q e i → Aligned Q e j →
        ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
          Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
          ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
            Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u) := by
  obtain ⟨x,ef,xe,xf,choose⟩ := particle_coupling_three w kc two three
  refine ⟨x,ef,(first x e).mpr xe,(second x e).mpr xf,?_⟩
  intro a b c d i j ra rb rc rd ri rj
  obtain ⟨H',ph,ha,hb,hc,left⟩ := choose a b c ra rb rc
  obtain ⟨J',pj,jd,ji,jj,right⟩ := choose d i j rd ri rj
  obtain ⟨test,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second ph pj
  refine ⟨_,test,(ea e a).mpr ha,(ea f b).mpr hb,(ea x c).mpr hc,
    (fb e d).mpr jd,(fb f i).mpr ji,(fb x j).mpr jj,?_⟩
  intro Ψ other a' b' c' d' i' j'
  have rows := ((select Ψ).mp other).2
  have eh := left _ (rows e) a' b' c'
  have fj := right _ (rows f) d' i' j'
  exact particle_coupling_unique w kc two three select test other
    (fun y z => (ea y z).trans (eh y z)) (fun y z => (fb y z).trans (fj y z))

#print axioms particle_coupling_unique
#print axioms particle_coupling_expand
#print axioms particle_coupling_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
