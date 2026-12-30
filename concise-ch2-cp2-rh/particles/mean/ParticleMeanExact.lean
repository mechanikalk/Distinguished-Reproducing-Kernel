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

/-- Testing the unscaled maps directly is equivalent to
    testing the classified graph after multiplication by the
    critical gap. No adjustable multiplier remains. -/
theorem particle_mean_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rz : Aligned Q e Z)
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
    (∀ H' I' J', cycle H' I' J' →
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
          (returns q J' H' I' ↔ SameRow Q q u))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) := by
  intro scale cycle passes maps mix returns valid read all H' I' J' orbit
  obtain ⟨test,_,law,complete⟩ := all H' I' J' orbit
  constructor
  · intro hit
    obtain ⟨ok,j,mj,jz⟩ := law.mp hit
    exact particle_mean_adjust w kc lp two three times H' j Z ok mj (am_reverse w jz)
  intro pass
  have ok := test.mpr ⟨Z,rz,pass⟩
  obtain ⟨j,v,_,_,_,_,vj,row,only,_⟩ := complete ok
  have zv := (only Z rz).mp pass.2.1
  exact law.mpr ⟨ok,j,(row j).mpr am_refl,am_move w (am_reverse w vj) am_refl (am_rev zv) am_refl⟩

/-- A fixed live multiplier can be canceled from the two full
    graphs. Equality of names is never needed. -/
theorem particle_mean_cancel (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (eq : Equivalent (SectionScale Q e o Z H') (SectionScale Q e o Z I')) :
    Equivalent H' I' := by
  intro x y
  obtain ⟨_,zy,_⟩ := am_total w rz y
  constructor
  · intro h
    obtain ⟨_,xi,zi⟩ := (eq x _).mp ⟨y,h,zy⟩
    exact particle_section_rows w kc pi.1 xi ((am_cancel w nz zi zy).mpr am_refl)
  intro h
  obtain ⟨_,xi,zi⟩ := (eq x _).mpr ⟨y,h,zy⟩
  exact particle_section_rows w kc ph.1 xi ((am_cancel w nz zi zy).mpr am_refl)

#print axioms particle_mean_exact
#print axioms particle_mean_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
