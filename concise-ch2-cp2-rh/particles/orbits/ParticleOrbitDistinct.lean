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

/-- All fifteen comparisons of the six representatives fail.
    Separate unequal orders by their scaling laws. Within an
    order distinguish the existence of a perpendicular blank pair. -/
theorem particle_orbit_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ H' F' A' B' D' U',
      (ResolvedLine Q e o K L H' ∧ PowerSpace Q e o K o H' ∧ ¬ FrameZeros Q e o H') ∧
      (ResolvedLine Q e o K L F' ∧ PowerSpace Q e o K e F' ∧ ¬ FrameZeros Q e o F') ∧
      (ResolvedLine Q e o K L A' ∧ PowerSpace Q e o K r A' ∧ ¬ FrameZeros Q e o A') ∧
      (ResolvedLine Q e o K L B' ∧ PowerSpace Q e o K r B' ∧ FrameZeros Q e o B') ∧
      (ResolvedLine Q e o K L D' ∧ PowerSpace Q e o K t D' ∧ ¬ FrameZeros Q e o D') ∧
      (ResolvedLine Q e o K L U' ∧ PowerSpace Q e o K t U' ∧ FrameZeros Q e o U') ∧
      (¬ SharedRay Q e o K L H' F') ∧
      (¬ SharedRay Q e o K L H' A') ∧
      (¬ SharedRay Q e o K L H' B') ∧
      (¬ SharedRay Q e o K L H' D') ∧
      (¬ SharedRay Q e o K L H' U') ∧
      (¬ SharedRay Q e o K L F' A') ∧
      (¬ SharedRay Q e o K L F' B') ∧
      (¬ SharedRay Q e o K L F' D') ∧
      (¬ SharedRay Q e o K L F' U') ∧
      (¬ SharedRay Q e o K L A' B') ∧
      (¬ SharedRay Q e o K L A' D') ∧
      (¬ SharedRay Q e o K L A' U') ∧
      (¬ SharedRay Q e o K L B' D') ∧
      (¬ SharedRay Q e o K L B' U') ∧
      (¬ SharedRay Q e o K L D' U') ∧
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,cover⟩ := particle_orbit_six w kc lp two three four
  have apart : ∀ {i j I' J'}, ro_less Q e o i j → PowerSpace Q e o K i I' →
      ResolvedLine Q e o K L J' → PowerSpace Q e o K j J' → ¬ SharedRay Q e o K L I' J' := by
    intro i j I' J' lt pi live pj move
    obtain ⟨_,_,hit,nz⟩ := live.2.1
    have same := particle_orbit_power w kc lp two three pi pj.1 move
    exact ro_strict w lt (particle_order_separate w kc two three same pj hit nz)
  have mixed : ∀ {I' J'}, ResolvedLine Q e o K L I' → ResolvedLine Q e o K L J' →
      (¬ FrameZeros Q e o I') → FrameZeros Q e o J' → ¬ SharedRay Q e o K L I' J' :=
    fun {_ _} i j ni zj move => ni ((particle_orbit_zeros w kc lp two three i.1 j.1 move).mpr zj)
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have ot := ro_trans w or' rt
  have et := ro_trans w er rt
  exact ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,
    apart oe hh.2.1 hf.1 hf.2.1,
    apart or' hh.2.1 ha.1 ha.2.1,
    apart or' hh.2.1 hb.1 hb.2.1,
    apart ot hh.2.1 hd.1 hd.2.1,
    apart ot hh.2.1 hu.1 hu.2.1,
    apart er hf.2.1 ha.1 ha.2.1,
    apart er hf.2.1 hb.1 hb.2.1,
    apart et hf.2.1 hd.1 hd.2.1,
    apart et hf.2.1 hu.1 hu.2.1,
    mixed ha.1 hb.1 ha.2.2 hb.2.2,
    apart rt ha.2.1 hd.1 hd.2.1,
    apart rt ha.2.1 hu.1 hu.2.1,
    apart rt hb.2.1 hd.1 hd.2.1,
    apart rt hb.2.1 hu.1 hu.2.1,
    mixed hd.1 hu.1 hd.2.2 hu.2.2,cover⟩

#print axioms particle_orbit_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
