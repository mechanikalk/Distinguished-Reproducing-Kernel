import ParticleOrbitCover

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

theorem particle_orbit_six (w : rw_marked Q e o f M D₀ P)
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
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨x,H',F',_,A',B',_,D',U',_,_,_,_,_,hh,hf,_,ha,hb,_,hd,hu,_,_,
    _,_,_,_,_,_,_,_,_,_,⟨nh,nf,na,zb,nd,zu⟩,cover⟩ := particle_orbit_cover w kc lp two three four
  have live : ∀ {j n S'}, (PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e) →
      ResolvedLine Q e o K L S' := fun {_ _ _} h =>
    particle_orbit_marked w kc lp h.1 ⟨x,e,h.2.2,am_one_live w⟩ h.2.1
  exact ⟨H',F',A',B',D',U',⟨live hh,hh.1,nh⟩,⟨live hf,hf.1,nf⟩,⟨live ha,ha.1,na⟩,
    ⟨live hb,hb.1,zb⟩,⟨live hd,hd.1,nd⟩,⟨live hu,hu.1,zu⟩,cover⟩

/-- Within one order the two possible zero patterns separate
    the remaining alternatives. A sign or an orientation of an
    axis is never needed to compare the two readings. -/
theorem particle_orbit_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) :
    ∃ I' J', SectionSpan Q e o (fun _ => True) K I' ∧ SectionSpan Q e o (fun _ => True) K J' ∧
      ∀ S', ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (¬ FrameZeros Q e o S' ∧ SharedRay Q e o K L I' S') ∨
        (FrameZeros Q e o S' ∧ SharedRay Q e o K L J' S') := by
  obtain ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,cover⟩ := particle_orbit_six w kc lp two three four
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have ot := ro_trans w or' rt
  have et := ro_trans w er rt
  have bad : ∀ {a b}, ro_less Q e o a b → SameRow Q j a → SameRow Q j b → False :=
    fun {_ _} lt ja jb => ro_strict w lt (am_trans (am_rev ja) jb)
  have carry : ∀ {P' S'}, ResolvedLine Q e o K L P' → ResolvedLine Q e o K L S' →
      SharedRay Q e o K L P' S' → (FrameZeros Q e o P' ↔ FrameZeros Q e o S') :=
    fun {_ _} p s => particle_orbit_zeros w kc lp two three p.1 s.1
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · refine ⟨H',H',hh.1.1,hh.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨_,hit⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact .inl ⟨fun z => hh.2.2 ((carry hh.1 s hit).mpr z),hit⟩
    · exact (bad oe jo je).elim
    · exact (bad or' jo jr).elim
    exact (bad ot jo jt).elim
  · refine ⟨F',F',hf.1.1,hf.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨jo,_⟩|⟨_,hit⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact (bad oe jo je).elim
    · exact .inl ⟨fun z => hf.2.2 ((carry hf.1 s hit).mpr z),hit⟩
    · exact (bad er je jr).elim
    exact (bad et je jt).elim
  · refine ⟨A',B',ha.1.1,hb.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨jo,_⟩|⟨je,_⟩|⟨_,hit|hit⟩|⟨jt,_⟩
    · exact (bad or' jo jr).elim
    · exact (bad er je jr).elim
    · exact .inl ⟨fun z => ha.2.2 ((carry ha.1 s hit).mpr z),hit⟩
    · exact .inr ⟨(carry hb.1 s hit).mp hb.2.2,hit⟩
    exact (bad rt jr jt).elim
  refine ⟨D',U',hd.1.1,hu.1.1,?_⟩
  intro S' s power
  rcases cover S' j s power with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨_,hit|hit⟩
  · exact (bad ot jo jt).elim
  · exact (bad et je jt).elim
  · exact (bad rt jr jt).elim
  · exact .inl ⟨fun z => hd.2.2 ((carry hd.1 s hit).mpr z),hit⟩
  exact .inr ⟨(carry hu.1 s hit).mp hu.2.2,hit⟩

#print axioms particle_orbit_six
#print axioms particle_orbit_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
