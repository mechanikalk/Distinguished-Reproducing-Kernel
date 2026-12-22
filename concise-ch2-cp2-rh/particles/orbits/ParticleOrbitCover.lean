import ParticleOrbitIndex
import ParticleOrbitSwap
import ParticleOrbitPatterns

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

/-- The primitive interchange moves all ten product witnesses
    in one operation. Moving a reference back to the marked point
    then places every resolved line among the six representatives. -/
theorem particle_orbit_cover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      (∃ R', TableAction K R' ∧ TableAction L R' ∧
        SectionMove R' H' H' ∧ SectionMove R' B' B' ∧
        SectionMove R' F' G' ∧ SectionMove R' G' F' ∧
        SectionMove R' A' C' ∧ SectionMove R' C' A' ∧
        SectionMove R' D' W' ∧ SectionMove R' W' D' ∧
        SectionMove R' U' V' ∧ SectionMove R' V' U') ∧
      ((¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧
        (¬ FrameZeros Q e o A') ∧ FrameZeros Q e o B' ∧
        (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U') ∧
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  have swap := particle_orbit_swap w kc lp two three hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1
    hc.1.1 hd.1.1 hu.1.1 hv.1.1 hw.1.1 pair all ff fg gg fa fb gc gb
  have zeros := particle_orbit_patterns w kc lp two three hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1
    hd.1.1 hu.1.1 pair all ff fg fa fb
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,ff,fg,gg,fa,fb,fc,gc,ga,gb,swap,zeros,?_⟩
  obtain ⟨R',kr,lr,_,_,fg',_,ac,_,dw,_,uv,_⟩ := swap
  intro S' j hit sj
  obtain ⟨n,cn,report,read⟩ := particle_orbit_index w kc lp two three four hit sj
  have order : SectionOrder Q e o K j := ⟨S',sj.1,hit.2.1,sj.2⟩
  have atIndex : ∀ {d m T'}, SameRow Q j d → SameRow Q n m →
      (PowerSpace Q e o K d T' ∧ AxisWeight Q e o K L m T' ∧ T' x e) →
      SharedRay Q e o K L T' S' := fun {_ _ _} jd nm entry =>
    read _ _ _ jd nm entry.1 entry.2.1 ⟨x,e,entry.2.2,am_one_live w⟩
  have via : ∀ {I' J'}, SectionSpan Q e o (fun _ => True) K I' →
      SectionSpan Q e o (fun _ => True) K J' → SectionMove R' I' J' →
      SharedRay Q e o K L J' S' → SharedRay Q e o K L I' S' := fun {_ _} si sk motion rest =>
    particle_orbit_trans w kc two three si sk sj.1 (particle_orbit_motion w kc two three sk kr lr motion) rest
  rcases (particle_line_domain w kc two three four j n).mp ⟨order,cn,report⟩ with
    ⟨jo,no⟩|⟨je,no|ne⟩|⟨jr,no|ne|nr⟩|⟨jt,no|ne|nr|nt⟩
  · exact .inl ⟨jo,atIndex jo no hh⟩
  · exact .inr (.inl ⟨je,atIndex je no hf⟩)
  · exact .inr (.inl ⟨je,via hf.1.1 hg.1.1 fg' (atIndex je ne hg)⟩)
  · exact .inr (.inr (.inl ⟨jr,.inl (atIndex jr no ha)⟩))
  · exact .inr (.inr (.inl ⟨jr,.inr (atIndex jr ne hb)⟩))
  · exact .inr (.inr (.inl ⟨jr,.inl (via ha.1.1 hc.1.1 ac (atIndex jr nr hc))⟩))
  · exact .inr (.inr (.inr ⟨jt,.inl (atIndex jt no hd)⟩))
  · exact .inr (.inr (.inr ⟨jt,.inr (atIndex jt ne hu)⟩))
  · exact .inr (.inr (.inr ⟨jt,.inr (via hu.1.1 hv.1.1 uv (atIndex jt nr hv))⟩))
  exact .inr (.inr (.inr ⟨jt,.inl (via hd.1.1 hw.1.1 dw (atIndex jt nt hw))⟩))

#print axioms particle_orbit_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
