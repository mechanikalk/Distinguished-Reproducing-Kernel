import ParticleCompositionReturn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Every ordering gives the same pointwise graph. Whenever an
    intermediate product is in the span, either outer multiplication
    tests exactly that graph on any proposed section. No factor is
    cancelled, so blank readings are included. -/
theorem particle_center_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ F' G' H', SectionSpan Q e o (fun _ => True) K F' →
      SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
      let order := fun (A B C W : X → X → Prop) =>
        (∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i →
          (W x z ↔ am_mul Q e o i c z)) ∧
        ∀ I D, SectionSpan Q e o (fun _ => True) K I → SectionSpan Q e o (fun _ => True) K D →
          SectionProduct Q e o A B I →
          (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
          (SectionProduct Q e o C I D ↔ Equivalent D W)
      ∃ W' : X → X → Prop, (∀ x, ∃ z, W' x z) ∧ order F' G' H' W' ∧ order G' F' H' W' ∧
        order G' H' F' W' ∧ order H' G' F' W' ∧ order H' F' G' W' ∧ order F' H' G' W' := by
  intro F' G' H' sf sg sh
  let W := fun x z => ∃ a b c i, F' x a ∧ G' x b ∧ H' x c ∧ am_mul Q e o a b i ∧ am_mul Q e o i c z
  let span := SectionSpan Q e o (fun _ => True) K
  let read := fun (A B C : X → X → Prop) =>
    ∀ x a b c i z, A x a → B x b → C x c → am_mul Q e o a b i → (W x z ↔ am_mul Q e o i c z)
  have total : ∀ {A}, span A → ∀ x, ∃ a, A x a := by
    intro A sa x
    exact (particle_span w kc two three sa x).1
  have start : read F' G' H' := by
    intro x a b c i z ax bx cx ab
    refine ⟨?_,fun iz => ⟨a,b,c,i,ax,bx,cx,ab,iz⟩⟩
    rintro ⟨_,_,_,_,fx,gx,hx,fg,iz⟩
    have same := am_congr w fg ab (particle_section_single w kc two three sf fx ax)
      (particle_section_single w kc two three sg gx bx)
    exact am_move w iz same (particle_section_single w kc two three sh hx cx) am_refl
  have swap : ∀ {A B C}, span A → read A B C → read B A C := by
    intro A B C sa law x b a c i z bx ax cx ba
    exact law x a b c i z ax bx cx (aq_comm w ba (particle_section_aligned w kc sa ax))
  have rotate : ∀ {A B C}, span A → span C → read A B C → read B C A := by
    intro A B C sa sc law x b c a j z bx cx ax bc
    have ra := particle_section_aligned w kc sa ax
    have rj := am_closed w bc (particle_section_aligned w kc sc cx)
    obtain ⟨i,ab,_⟩ := am_total w ra b
    exact (law x a b c i z ax bx cx ab).trans
      ⟨fun iz => aq_comm w (particle_reassociate w ab bc iz) rj,
        fun jz => am_compose w ab bc (aq_comm w jz ra)⟩
  have certify : ∀ {A B C}, span A → span B → span C → read A B C →
      ∀ I D, span I → span D → SectionProduct Q e o A B I →
        (SectionProduct Q e o I C D ↔ Equivalent D W) ∧
        (SectionProduct Q e o C I D ↔ Equivalent D W) := by
    intro A B C sa sb sc law I D si sd prod
    have same : SectionProduct Q e o I C D ↔ Equivalent D W := by
      constructor
      · intro outer x z
        obtain ⟨a,ax⟩ := total sa x
        obtain ⟨b,bx⟩ := total sb x
        obtain ⟨c,cx⟩ := total sc x
        obtain ⟨i,ix⟩ := total si x
        have test := law x a b c i z ax bx cx (prod x a b i ax bx ix)
        refine ⟨fun dz => test.mpr (outer x i c z ix cx dz),?_⟩
        intro wz
        obtain ⟨d,dx⟩ := total sd x
        exact particle_section_rows w kc sd dx
          (am_congr w (outer x i c d ix cx dx) (test.mp wz) am_refl am_refl)
      intro eq x i c z ix cx dz
      obtain ⟨a,ax⟩ := total sa x
      obtain ⟨b,bx⟩ := total sb x
      exact (law x a b c i z ax bx cx (prod x a b i ax bx ix)).mp ((eq x z).mp dz)
    have flip : SectionProduct Q e o C I D ↔ SectionProduct Q e o I C D :=
      ⟨fun p x i c z ix cx dz => aq_comm w (p x c i z cx ix dz) (particle_section_aligned w kc si ix),
        fun p x c i z cx ix dz => aq_comm w (p x i c z ix cx dz) (particle_section_aligned w kc sc cx)⟩
    exact ⟨same,flip.trans same⟩
  have ghf := rotate sf sh start
  have hfg := rotate sg sf ghf
  refine ⟨W,?_,⟨start,certify sf sg sh start⟩,
    ⟨swap sf start,certify sg sf sh (swap sf start)⟩,⟨ghf,certify sg sh sf ghf⟩,
    ⟨swap sg ghf,certify sh sg sf (swap sg ghf)⟩,⟨hfg,certify sh sf sg hfg⟩,
    ⟨swap sh hfg,certify sf sh sg (swap sh hfg)⟩⟩
  intro x
  obtain ⟨a,ax⟩ := total sf x
  obtain ⟨b,bx⟩ := total sg x
  obtain ⟨c,cx⟩ := total sh x
  obtain ⟨i,ab,_⟩ := am_total w (particle_section_aligned w kc sf ax) b
  obtain ⟨z,iz,_⟩ := am_total w (am_closed w ab (particle_section_aligned w kc sg bx)) c
  exact ⟨z,a,b,c,i,ax,bx,cx,ab,iz⟩

#print axioms particle_center_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
