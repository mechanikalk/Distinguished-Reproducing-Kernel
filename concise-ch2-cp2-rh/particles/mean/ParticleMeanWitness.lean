import ParticleMeanTurn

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

/-- A normalized solution with unequal endpoints gives an
    unscaled exact triple, still with unequal endpoints. -/
theorem particle_mean_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) →
    (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) →
    (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
      ¬ SameRow Q i k) := by
  intro cycle passes maps mix returns read cycles old
  rintro ⟨H',i,k,pass,ei,fk,diff⟩
  obtain ⟨I',J',ph,pi,pj,ih,ji,hj⟩ := cycles H' pass.1
  obtain ⟨s,rs,ns,_,ck,_,_,_,_,laws⟩ := old H' pass
  have rescale := (particle_power_space w kc lp r).2.1.1
  obtain ⟨c,si,_⟩ := am_total w rs i
  obtain ⟨q,sk,_⟩ := am_total w rs k
  exact ⟨SectionScale Q e o s H',SectionScale Q e o s I',SectionScale Q e o s J',c,q,
    ⟨rescale s _ rs ph,rescale s _ rs pi,rescale s _ rs pj,
      section_scale (R:=R') (F:=I') (G:=H') (a:=s) ih,
      section_scale (R:=R') (F:=J') (G:=I') (a:=s) ji,
      section_scale (R:=R') (F:=H') (G:=J') (a:=s) hj⟩,
    ⟨ck,(laws I' J' pi pj ih ji hj s rs ns).1.mpr am_refl⟩,⟨i,ei,si⟩,⟨k,fk,sk⟩,
    fun eq => diff ((am_cancel w ns si sk).mpr eq)⟩

#print axioms particle_mean_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
