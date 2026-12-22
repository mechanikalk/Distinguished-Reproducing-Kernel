import ParticleJointWitnesses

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

/-- Match each simultaneous witness to the earlier orbit classification
    by its order and the existence of a perpendicular pair of zeros.
    The same six witnesses are separated and cover every resolved line. -/
theorem particle_joint_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∃ x H' F' B' A' D' U',
      let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
      hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
      (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
      (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' ∧
      (¬ SharedRay Q e o K L H' F') ∧ (¬ SharedRay Q e o K L H' B') ∧
      (¬ SharedRay Q e o K L H' A') ∧ (¬ SharedRay Q e o K L H' D') ∧
      (¬ SharedRay Q e o K L H' U') ∧ (¬ SharedRay Q e o K L F' B') ∧
      (¬ SharedRay Q e o K L F' A') ∧ (¬ SharedRay Q e o K L F' D') ∧
      (¬ SharedRay Q e o K L F' U') ∧ (¬ SharedRay Q e o K L B' A') ∧
      (¬ SharedRay Q e o K L B' D') ∧ (¬ SharedRay Q e o K L B' U') ∧
      (¬ SharedRay Q e o K L A' D') ∧ (¬ SharedRay Q e o K L A' U') ∧
      (¬ SharedRay Q e o K L D' U') ∧
      ∀ J', ResolvedLine Q e o K L J' →
        SharedRay Q e o K L H' J' ∨ SharedRay Q e o K L F' J' ∨
        SharedRay Q e o K L B' J' ∨ SharedRay Q e o K L A' J' ∨
        SharedRay Q e o K L D' J' ∨ SharedRay Q e o K L U' J' := by
  obtain ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu⟩ := grid
  obtain ⟨H₀,F₀,A₀,B₀,D₀',U₀,oh,of',oa,ob,od,ou,
    nHF,nHA,nHB,nHD,nHU,nFA,nFB,nFD,nFU,nAB,nAD,nAU,nBD,nBU,nDU,cover⟩ :=
    particle_orbit_distinct w kc lp two three four
  let link := fun I' J' => SectionSpan Q e o (fun _ => True) K I' ∧
    SectionSpan Q e o (fun _ => True) K J' ∧ SharedRay Q e o K L I' J'
  have align : ∀ {I' J' j}, ResolvedLine Q e o K L I' → PowerSpace Q e o K j I' →
      ResolvedLine Q e o K L J' → PowerSpace Q e o K j J' →
      (FrameZeros Q e o I' ↔ FrameZeros Q e o J') → link I' J' :=
    fun {_ _ j} i pi j' pj same =>
      ⟨pi.1,pj.1,(particle_orbit_class w kc lp two three four i j').mpr ⟨⟨j,pi,pj⟩,same⟩⟩
  have blank : ∀ {I' J'}, (¬ FrameZeros Q e o I') → (¬ FrameZeros Q e o J') →
      (FrameZeros Q e o I' ↔ FrameZeros Q e o J') :=
    fun {_ _} ni nj => ⟨fun z => (ni z).elim,fun z => (nj z).elim⟩
  have lh := align hh.2.2 hh.1.1 oh.1 oh.2.1 (blank nh oh.2.2)
  have lf := align hf.2.2 hf.1.1 of'.1 of'.2.1 (blank nf of'.2.2)
  have lb := align hb.2.2 hb.1.1 ob.1 ob.2.1 ⟨fun _ => ob.2.2,fun _ => zb⟩
  have la := align ha.2.2 ha.1.1 oa.1 oa.2.1 (blank na oa.2.2)
  have ld := align hd.2.2 hd.1.1 od.1 od.2.1 (blank nd od.2.2)
  have lu := align hu.2.2 hu.1.1 ou.1 ou.2.1 ⟨fun _ => ou.2.2,fun _ => zu⟩
  have apart : ∀ {I' J' V' W'}, link I' V' → link J' W' →
      (¬ SharedRay Q e o K L V' W') → ¬ SharedRay Q e o K L I' J' := by
    intro I' J' V' W' iv jw no ij
    have vi := particle_orbit_symm w kc two three iv.1 iv.2.1 iv.2.2
    have vj := particle_orbit_trans w kc two three iv.2.1 iv.1 jw.1 vi ij
    exact no (particle_orbit_trans w kc two three iv.2.1 jw.1 jw.2.1 vj jw.2.2)
  have nBA : ¬ SharedRay Q e o K L B₀ A₀ :=
    fun ba => nAB (particle_orbit_symm w kc two three ob.1.1 oa.1.1 ba)
  refine ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu,
    apart lh lf nHF,apart lh lb nHB,apart lh la nHA,apart lh ld nHD,apart lh lu nHU,
    apart lf lb nFB,apart lf la nFA,apart lf ld nFD,apart lf lu nFU,
    apart lb la nBA,apart lb ld nBD,apart lb lu nBU,
    apart la ld nAD,apart la lu nAU,apart ld lu nDU,?_⟩
  intro J' resolved
  obtain ⟨j,_,pj,_⟩ := particle_orbit_order w kc lp two three four resolved
  have via : ∀ {I' V'}, link I' V' → SharedRay Q e o K L V' J' → SharedRay Q e o K L I' J' :=
    fun {_ _} iv => particle_orbit_trans w kc two three iv.1 iv.2.1 resolved.1 iv.2.2
  rcases cover J' j resolved pj with ⟨_,m⟩|⟨_,m⟩|⟨_,m|m⟩|⟨_,m|m⟩
  · exact .inl (via lh m)
  · exact .inr (.inl (via lf m))
  · exact .inr (.inr (.inr (.inl (via la m))))
  · exact .inr (.inr (.inl (via lb m)))
  · exact .inr (.inr (.inr (.inr (.inl (via ld m)))))
  exact .inr (.inr (.inr (.inr (.inr (via lu m)))))

/-- Every resolved line has a representative with both a scaling
    order and a two-motion trace gain for these same motions. -/
theorem particle_joint_cover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∀ J', ResolvedLine Q e o K L J' → ∃ F' j p, JointMode Q e o K R' S' j p F' ∧
      ResolvedLine Q e o K L F' ∧ SharedRay Q e o K L F' J' := by
  obtain ⟨_,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cover⟩ := particle_joint_distinct w kc lp two three four grid
  intro J' resolved
  rcases cover J' resolved with m|m|m|m|m|m
  · exact ⟨H',o,r,hh.1,hh.2.2,m⟩
  · exact ⟨F',e,e,hf.1,hf.2.2,m⟩
  · exact ⟨B',r,r,hb.1,hb.2.2,m⟩
  · exact ⟨A',r,g,ha.1,ha.2.2,m⟩
  · exact ⟨D',t,h,hd.1,hd.2.2,m⟩
  exact ⟨U',t,e,hu.1,hu.2.2,m⟩

#print axioms particle_joint_distinct
#print axioms particle_joint_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
