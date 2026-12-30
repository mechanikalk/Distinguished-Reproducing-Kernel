import ParticleMeanNormalize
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

/-- The two weak tests, the ability to normalize into the
    previously classified family, and exact composition at some
    scale give the same solutions. Exact composition at the
    original scale fixes the cyclic mean itself. -/
theorem particle_mean_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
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
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
      am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
      (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
      passes (scale v H')) →
    (∀ H' I' J' j v, cycle H' I' J' → am_mul Q e o v j e → passes (scale v H') →
    ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
      TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
      Equivalent (maps u H') (maps s (scale v H')) ∧
      am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
      ∀ q, Aligned Q e q → ¬ SameRow Q q o →
      (returns q H' I' J' ↔ SameRow Q q u) ∧
      (returns q I' J' H' ↔ SameRow Q q u) ∧
      (returns q J' H' I' ↔ SameRow Q q u)) →
    ∀ H' I' J', cycle H' I' J' →
      (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
      (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
      (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
      (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
        am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
        (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
        passes (scale v H') ∧
        ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
          Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
          TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
          Equivalent (maps u H') (maps s (scale v H')) ∧
          am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
          ∀ q, Aligned Q e q → ¬ SameRow Q q o →
          (returns q H' I' J' ↔ SameRow Q q u) ∧
          (returns q I' J' H' ↔ SameRow Q q u) ∧
          (returns q J' H' I' ↔ SameRow Q q u)) := by
  intro scale cycle passes maps mix returns valid read normalize turn H' I' J' orbit
  have ph := orbit.1
  have pi := orbit.2.1
  have pj := orbit.2.2.1
  have exactAt : ∀ j v, am_mul Q e o v j e → passes (scale v H') →
      ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J') := by
    intro j v vj selected
    obtain ⟨_,u,_,_,_,ru,nu,_,_,ck,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj selected
    exact ⟨u,ru,ck,(laws u ru nu).1.mpr am_refl⟩
  have scaled : valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J') := by
    constructor
    · intro hit
      obtain ⟨_,_,_,_,_,_,vj,_,_,pass⟩ := normalize H' hit
      exact exactAt _ _ vj pass
    rintro ⟨u,ru,exact'⟩
    exact particle_mean_descend w kc lp two three orbit ru exact'
  refine ⟨?_,scaled,?_,?_⟩
  · constructor
    · intro hit
      obtain ⟨_,v,_,_,rv,_,_,_,_,pass⟩ := normalize H' hit
      exact ⟨v,rv,pass⟩
    rintro ⟨v,rv,pass⟩
    obtain ⟨j,_,row⟩ := means H' ph
    obtain ⟨b,vj,_⟩ := am_total w rv j
    obtain ⟨_,_,other⟩ := means _ pass.1
    have be := am_trans ((other b).mp (times _ _ _ _ ((row j).mpr am_refl) vj))
      (am_rev ((other e).mp pass.2.1))
    exact scaled.mpr (exactAt j v (am_move w vj am_refl am_refl be) pass)
  · have identity := particle_mean_unit w kc ph pi pj
    have space := (particle_power_space w kc lp r).2.1.1
    have rep := particle_mean_identity w kc ph
    constructor
    · rintro ⟨action,eq⟩
      have ke := (particle_mean_action w kc lp two three (space e _ am_unit ph) rep action).1
      have hit := scaled.mpr ⟨e,am_unit,ke,identity.mpr eq⟩
      obtain ⟨j,v,_,_,_,_,vj,row,_,pass⟩ := normalize H' hit
      obtain ⟨s,u,_,_,sz,_,_,_,uj,_,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj pass
      have eu := (laws e am_unit (am_one_live w)).1.mp (identity.mpr eq)
      have js := am_congr w am_one_left uj eu am_refl
      exact ⟨hit,j,(row j).mpr am_refl,am_move w sz (am_rev js) am_refl am_refl⟩
    rintro ⟨hit,c,mc,cz⟩
    obtain ⟨j,v,_,_,_,_,vj,row,_,pass⟩ := normalize H' hit
    obtain ⟨s,u,_,_,sz,_,_,sv,_,ck,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj pass
    have nz : ¬ SameRow Q Z o := fun h => am_one_live w ((am_zero w sz).mpr (.inr h))
    have sj := am_trans (particle_action_cancel w nz sz cz) ((row c).mp mc)
    have eu := am_congr w (am_reverse w vj) sv (am_rev sj) am_refl
    have rep' : Equivalent H' (scale u H') := by
      intro x y
      constructor
      · exact fun xy => ⟨y,xy,am_move w am_one_left eu am_refl am_refl⟩
      rintro ⟨i,xi,ui⟩
      exact (rep x y).mp ⟨i,xi,am_move w ui (am_rev eu) am_refl am_refl⟩
    exact ⟨(particle_mean_action w kc lp two three ph rep' ck).1,
      identity.mp ((laws e am_unit (am_one_live w)).1.mpr eu)⟩
  intro hit
  obtain ⟨j,v,rj,nj,rv,nv,vj,row,only,pass⟩ := normalize H' hit
  exact ⟨j,v,rj,nj,rv,nv,vj,row,only,pass,turn H' I' J' j v orbit vj pass⟩

#print axioms particle_mean_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
