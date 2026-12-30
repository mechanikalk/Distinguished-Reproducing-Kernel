import ParticleGenerate
import ParticleSectorSplit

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

/-- A shared invariant family is minimal and live exactly when
    it consists of all sections with one attainable scaling law. -/
theorem particle_atoms (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    SharedAtom Q e o K L 𝒮 ↔
      ∃ j, SectionOrder Q e o K j ∧ ∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F' := by
  constructor
  · rintro ⟨space,live,minimal⟩
    obtain ⟨j,F',x,z,mem,power,hit,nz⟩ := particle_space_live w kc lp two three space live
    have sec := space.1 _ mem
    have all : ∀ G', PowerSpace Q e o K j G' → 𝒮 G' :=
      fun _ => particle_generate w kc lp two three four space mem power hit nz
    have back := minimal _ (particle_power_space w kc lp j) ⟨F',x,z,⟨sec,power⟩,hit,nz⟩ all
    exact ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,fun G' => ⟨back G',all G'⟩⟩
  rintro ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,same⟩
  have base := particle_power_space w kc lp j
  refine ⟨⟨fun G' h => ((same G').mp h).1,
    ⟨fun _ _ ra h => (same _).mpr (base.2.1.1 _ _ ra ((same _).mp h)),
      fun _ _ h g => (same _).mpr (base.2.1.2 _ _ ((same _).mp h) ((same _).mp g))⟩,
    fun _ _ h eq => (same _).mpr (base.2.2.1 _ _ ((same _).mp h) eq),
    fun _ _ _ kr lr h mv => (same _).mpr (base.2.2.2 _ _ _ kr lr ((same _).mp h) mv)⟩,
    ⟨F',x,z,(same _).mpr ⟨sec,power⟩,hit,nz⟩,?_⟩
  rintro 𝒯 sub ⟨G',y,v,mem,gv,nv⟩ within H' hh
  exact particle_generate w kc lp two three four sub mem
    ((same _).mp (within _ mem)).2 gv nv ((same H').mp hh)

/-- One live evaluation cannot belong to two different orders.
    Double its input and use faithfulness of the recovered powers. -/
theorem particle_order_separate (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : PowerSpace Q e o K j F') (second : PowerSpace Q e o K n F')
    (hit : F' x z) (nz : ¬ SameRow Q z o) : SameRow Q j n := by
  obtain ⟨_,rx,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) x
  obtain ⟨_,_,ra,az,va⟩ := first.2 _ _ _ _ rx hit
  obtain ⟨_,_,rb,bz,vb⟩ := second.2 _ _ _ _ rx hit
  have rz := particle_section_aligned w kc first.1 hit
  have eq := particle_section_single w kc two three first.1 va vb
  exact (rpow_faithful w two ra rb).mp
    ((am_cancel w nz (aq_comm w az rz) (aq_comm w bz rz)).mpr eq)

theorem particle_sector_equal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (order : SectionOrder Q e o K j) :
    (∀ F', PowerSpace Q e o K j F' ↔ PowerSpace Q e o K n F') ↔ SameRow Q j n := by
  constructor
  · intro eq
    obtain ⟨F',sec,⟨_,_,hit,nz⟩,power⟩ := order
    have first : PowerSpace Q e o K j F' := ⟨sec,power⟩
    exact particle_order_separate w kc two three first ((eq F').mp first) hit nz
  intro jn F'
  exact ⟨fun h => ⟨h.1,particle_power_rows w h.2 jn⟩,
    fun h => ⟨h.1,particle_power_rows w h.2 (am_rev jn)⟩⟩

#print axioms particle_atoms
#print axioms particle_order_separate
#print axioms particle_sector_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
