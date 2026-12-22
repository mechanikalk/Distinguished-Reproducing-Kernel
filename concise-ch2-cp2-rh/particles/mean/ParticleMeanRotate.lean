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

/-- Every exact product belongs to a full exact cycle. All
    three maps preserve the other face on the same inputs. -/
theorem particle_mean_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i) :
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
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) := by
  intro scale cycle passes maps mix returns valid read all H' I' J' orbit hit
  obtain ⟨_,_,test,complete⟩ := all H' I' J' orbit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,laws⟩ :=
    complete (test.mp hit).1
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨hi,ij,jh⟩ := laws e am_unit (am_one_live w)
  have eu := hi.mp ((particle_mean_unit w kc ph pi pj).mpr hit.2)
  obtain ⟨ki,li⟩ := particle_turns_cycle w kc lp two three kr ks inv area pi ih hit.1
  obtain ⟨kj,lj⟩ := particle_turns_cycle w kc lp two three kr ks inv area pj ji ki
  have lh := (particle_turns_cycle w kc lp two three kr ks inv area ph hj kj).2
  exact ⟨⟨ki,(particle_mean_unit w kc pi pj ph).mp (ij.mpr eu)⟩,
    ⟨kj,(particle_mean_unit w kc pj ph pi).mp (jh.mpr eu)⟩,lh,li,lj⟩

#print axioms particle_mean_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
