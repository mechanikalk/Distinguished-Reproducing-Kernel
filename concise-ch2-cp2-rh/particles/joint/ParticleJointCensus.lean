import ParticleJointRead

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
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The live reading places the joint mode in one minimal invariant
    family. Its order alone fixes both thermal counts, even if a different
    live member of the family supplies the probe. -/
theorem particle_joint_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (jm : JointMode Q e o K R' S' j p F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    SharedAtom Q e o K L (PowerSpace Q e o K j) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 F' → ∀ G', 𝒮 G' ↔ PowerSpace Q e o K j G') ∧
      ∃ m c, IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
        (∀ a b, SectorCensus Q e o (PowerSpace Q e o K j) a b ↔
          SameRow Q a m ∧ SameRow Q b c) ∧
        ∀ a b, ProjectionCensus Q e o j a b ↔ SameRow Q a m ∧ SameRow Q b c := by
  have order : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨m,next⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨c,mm,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cj next))) m
  obtain ⟨x,z,fx,nz⟩ := live
  refine ⟨(particle_atoms w kc lp two three four).mpr ⟨j,order,fun _ => Iff.rfl⟩,
    ?_,m,c,next,mm,?_,fun _ _ => thermal_census_shape w cj (an_swap w next) mm⟩
  · intro 𝒮 atom mem G'
    obtain ⟨n,ord,eq⟩ := (particle_atoms w kc lp two three four).mp atom
    have nj := particle_order_separate w kc two three ((eq _).mp mem) jm.1 fx nz
    exact (eq G').trans ((particle_sector_equal w kc two three ord).mpr nj G')
  intro a b
  constructor
  · rintro ⟨G',y,v,n,pg,gy,nv,power,census⟩
    have jn := particle_order_separate w kc two three pg ⟨pg.1,power⟩ gy nv
    have nm := (ag_rows w jn am_refl am_refl).mp next
    exact (thermal_census_shape w (count_move w cj jn) (an_swap w nm) mm).mp census
  intro rows
  exact ⟨F',x,z,j,jm.1,fx,nz,jm.1.2,(thermal_census_shape w cj (an_swap w next) mm).mpr rows⟩

#print axioms particle_joint_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
