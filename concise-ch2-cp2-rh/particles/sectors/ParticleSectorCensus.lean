import ParticleAtoms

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

/-- Use any live member with an observable scaling order as the
    probe. Read both thermal counts without giving a response label. -/
def SectorCensus (Q : X → X → Prop) (e o : X) (𝒮 : (X → X → Prop) → Prop) (h c : X) : Prop :=
  ∃ F' x z j, 𝒮 F' ∧ F' x z ∧ (¬ SameRow Q z o) ∧ SectionPower Q e o F' j ∧
    ProjectionCensus Q e o j h c

/-- Every such probe in a minimal family gives the same counts.
    The available chart coefficients and one normalized exchange
    mode are recovered for this very family. -/
theorem particle_sector_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (atom : SharedAtom Q e o K L 𝒮) :
    ∃ j m c l I J N W, SectionOrder Q e o K j ∧
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F') ∧
      IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧ IntrinsicSum Q l e c ∧
      ZLabel Q e o j l ∧ SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧
      (∀ a b, SectorCensus Q e o 𝒮 a b ↔ SameRow Q a m ∧ SameRow Q b c) ∧
      ∀ a b c d, (∃ F', 𝒮 F' ∧ SectionChart Q e o f F' a b c d) ↔
        Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d := by
  obtain ⟨j,order,same⟩ := (particle_atoms w kc lp two three four).mp atom
  obtain ⟨m,c,l,I,J,N,W,jm,_,mm,lc,label,unit,mode,_,_,_,slots⟩ :=
    particle_rank_census w kc lp two three four third twice neg rt j order
  refine ⟨j,m,c,l,I,J,N,W,order,same,jm,mm,lc,label,unit,mode,?_,?_⟩
  · intro a b
    constructor
    · rintro ⟨F',x,z,n,mem,hit,nz,power,census⟩
      have nj := particle_order_separate w kc two three ⟨atom.1.1 F' mem,power⟩ ((same F').mp mem) hit nz
      have cn := ((particle_order_range w kc two three four).mp ⟨F',atom.1.1 _ mem,⟨x,z,hit,nz⟩,power⟩).1
      have nm := (ag_rows w nj am_refl am_refl).mpr jm
      exact (thermal_census_shape w cn (an_swap w nm) mm).mp census
    intro rows
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨F',sec,⟨x,z,hit,nz⟩,power⟩ := order
    exact ⟨F',x,z,j,(same _).mpr ⟨sec,power⟩,hit,nz,power,
      (thermal_census_shape w cj (an_swap w jm) mm).mpr rows⟩
  intro a b c d
  constructor
  · rintro ⟨F',mem,chart⟩
    obtain ⟨sec,power⟩ := (same F').mp mem
    exact (slots a b c d).mp ⟨F',sec,power,chart⟩
  intro axis
  obtain ⟨F',sec,power,chart⟩ := (slots a b c d).mpr axis
  exact ⟨F',(same _).mpr ⟨sec,power⟩,chart⟩

#print axioms SectorCensus
#print axioms particle_sector_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
