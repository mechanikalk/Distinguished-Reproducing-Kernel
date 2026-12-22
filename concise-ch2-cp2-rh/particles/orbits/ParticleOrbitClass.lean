import ParticleOrbitSplit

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

theorem particle_orbit_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (first : ResolvedLine Q e o K L F') (second : ResolvedLine Q e o K L G') :
    SharedRay Q e o K L F' G' ↔
      (∃ j, PowerSpace Q e o K j F' ∧ PowerSpace Q e o K j G') ∧
      (FrameZeros Q e o F' ↔ FrameZeros Q e o G') := by
  constructor
  · intro move
    obtain ⟨j,_,pf,_⟩ := particle_orbit_order w kc lp two three four first
    exact ⟨⟨j,pf,particle_orbit_power w kc lp two three pf second.1 move⟩,
      particle_orbit_zeros w kc lp two three first.1 second.1 move⟩
  rintro ⟨⟨j,pf,pg⟩,same⟩
  have order : SectionOrder Q e o K j := ⟨F',pf.1,first.2.1,pf.2⟩
  obtain ⟨I',J',si,sj,choose⟩ := particle_orbit_split w kc lp two three four order
  have via : ∀ {S'}, SectionSpan Q e o (fun _ => True) K S' →
      SharedRay Q e o K L S' F' → SharedRay Q e o K L S' G' → SharedRay Q e o K L F' G' :=
    fun {_} ss sf sg => particle_orbit_trans w kc two three first.1 ss second.1
      (particle_orbit_symm w kc two three ss first.1 sf) sg
  rcases choose F' first pf with ⟨nf,fi⟩|⟨zf,fj⟩
  · rcases choose G' second pg with ⟨_,gi⟩|⟨zg,_⟩
    · exact via si fi gi
    exact (nf (same.mpr zg)).elim
  rcases choose G' second pg with ⟨ng,_⟩|⟨_,gj⟩
  · exact (ng (same.mp zf)).elim
  exact via sj fj gj

/-- The operator is independently recovered from order agreement
    and the projection trace. Its measured gain can replace the
    scaling order throughout the comparison of the two sections. -/
theorem particle_orbit_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (spectrum : (∀ j, SectionOrder Q e o K j → ∃ b,
      (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
      (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
      ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
    ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
      ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r)
    (first : ResolvedLine Q e o K L F') (second : ResolvedLine Q e o K L G') :
    SharedRay Q e o K L F' G' ↔
      (∃ b, OperatorGain Q e o 𝓣 b F' ∧ OperatorGain Q e o 𝓣 b G') ∧
      (FrameZeros Q e o F' ↔ FrameZeros Q e o G') := by
  have classify := particle_orbit_class w kc lp two three four first second
  constructor
  · intro move
    obtain ⟨⟨j,pf,pg⟩,flag⟩ := classify.mp move
    obtain ⟨b,_,_,read⟩ := spectrum.1 j ⟨F',pf.1,first.2.1,pf.2⟩
    exact ⟨⟨b,(read F').mpr pf,(read G').mpr pg⟩,flag⟩
  rintro ⟨⟨b,fb,gb⟩,flag⟩
  obtain ⟨x,z,fx,nz⟩ := first.2.1
  obtain ⟨j,order,eq⟩ := (spectrum.2 b).mp ⟨F',x,z,fb,fx,nz⟩
  obtain ⟨c,_,unique,read⟩ := spectrum.1 j order
  have bc := unique b eq
  have getPower : ∀ S', OperatorGain Q e o 𝓣 b S' → PowerSpace Q e o K j S' := by
    rintro S' ⟨T',op,applyGain⟩
    exact (read S').mp ⟨T',op,fun _ _ _ sa ta =>
      am_move w (applyGain _ _ _ sa ta) bc am_refl am_refl⟩
  exact classify.mpr ⟨⟨j,getPower F' fb,getPower G' gb⟩,flag⟩

#print axioms particle_orbit_class
#print axioms particle_orbit_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
