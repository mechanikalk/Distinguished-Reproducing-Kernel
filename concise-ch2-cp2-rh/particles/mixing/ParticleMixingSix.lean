import ParticleMixingBasis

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

/-- The full two-input test is exhausted by the six entries, in
    every exact basis, with unique scalar rows. -/
theorem particle_mixing_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (H' I' J' : X → X → Prop) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    let six := fun (H' I' J' : X → X → Prop) (a b c d u v : X) =>
      CrossEvaluation Q e o F' G' (mix H' I' J' a b c) (mix H' I' J' d u v)
    basis H' I' J' →
    (∀ a b c d u v, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      Aligned Q e d → Aligned Q e u → Aligned Q e v → Coupling Q e o t K (six H' I' J' a b c d u v)) ∧
    (∀ Φ, Coupling Q e o t K Φ →
      ∃ a b c d u v, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧
        Aligned Q e d ∧ Aligned Q e u ∧ Aligned Q e v ∧
        (∀ x, Equivalent (six H' I' J' a b c d u v x) (Φ x)) ∧
        ∀ A B C D U V, Aligned Q e A → Aligned Q e B → Aligned Q e C →
          Aligned Q e D → Aligned Q e U → Aligned Q e V →
          (∀ x, Equivalent (six H' I' J' A B C D U V x) (Φ x)) →
          SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D ∧ SameRow Q u U ∧ SameRow Q v V) := by
  intro mix basis six h
  have make := fun {H' I' : X → X → Prop} (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') =>
    particle_coupling_realize w kc lp two three select first second ph pi
  constructor
  · intro a b c d u v ra rb rc rd ru rv
    exact (make (h.1 _ _ _ ra rb rc) (h.1 _ _ _ rd ru rv)).1
  intro Φ test
  have rows := ((select Φ).mp test).2
  obtain ⟨a,b,c,ra,rb,rc,ec,left⟩ := h.2 _ (rows e)
  obtain ⟨d,u,v,rd,ru,rv,fv,right⟩ := h.2 _ (rows f)
  obtain ⟨ok,ea,fb⟩ := make (h.1 _ _ _ ra rb rc) (h.1 _ _ _ rd ru rv)
  have eq := particle_coupling_unique w kc two three select ok test
    (fun x z => (ea x z).trans (ec x z)) (fun x z => (fb x z).trans (fv x z))
  refine ⟨a,b,c,d,u,v,ra,rb,rc,rd,ru,rv,eq,?_⟩
  intro A B C D U V rA rB rC rD rU rV same
  obtain ⟨_,ea',fb'⟩ := make (h.1 _ _ _ rA rB rC) (h.1 _ _ _ rD rU rV)
  obtain ⟨aA,bB,cC⟩ := left _ _ _ rA rB rC (fun x z => (ea' x z).symm.trans (same e x z))
  exact ⟨aA,bB,cC,right _ _ _ rD rU rV (fun x z => (fb' x z).symm.trans (same f x z))⟩

#print axioms particle_mixing_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
