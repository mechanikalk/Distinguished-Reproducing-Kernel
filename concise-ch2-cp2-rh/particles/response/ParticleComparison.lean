import ParticleEigen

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

theorem particle_label_move (w : rw_marked Q e o f M D₀ P)
    (flux : ZFlux Q e o l j k a b) (lz : SameRow Q l z) :
    ZFlux Q e o z j k a b := by
  obtain ⟨_,_,_,_,_,jk,kr,kb,ja,ch,rh,la⟩ := flux
  exact ⟨_,_,_,_,_,jk,kr,kb,ja,ch,rh,am_move w la lz am_refl am_refl⟩

/-- The constant polynomial itself realizes the blank label. -/
theorem particle_constant (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    RadialFlux Q e o r t k o o o o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have off : ∀ {a b}, Aligned Q e a → IntrinsicSum Q a e b → ZFlux Q e o o a b o o := by
    intro a b ra ab
    obtain ⟨c,bc⟩ := (an_group w).reversible.toProbeSum.total b e
    have rb := an_sum_axis w ra am_unit ab
    have rc := an_sum_axis w rb am_unit bc
    exact ⟨c,o,o,o,o,ab,bc,am_zero_right w rb,am_zero_right w ra,(zero o).1,
      am_zero_right w rc,am_zero_left⟩
  have rr := an_sum_axis w am_unit am_unit two
  exact ⟨⟨r,o,o,o,o,(zero e).1,two,am_one_left,am_zero_left,(zero o).1,
    am_zero_right w rr,am_zero_left⟩,off am_unit two,off rr three,off (an_sum_axis w rr am_unit three) four⟩

/-- The spectral comparison includes arbitrary, unnormalized profiles.
    Only the output comparison refers to a proposed multiplier. -/
theorem particle_comparison (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (unit : SameRow Q U e) (inv : IntrinsicSum Q e V o)
    (ru : Aligned Q e U) (rv : Aligned Q e V) :
    (∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∃ A E F G, FluxAction Q e o U V r t k a b c d A E F G ∧
        Aligned Q e A ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G ∧
        ∀ i j n l, FluxAction Q e o U V r t k a b c d i j n l →
          SameRow Q i A ∧ SameRow Q j E ∧ SameRow Q n F ∧ SameRow Q l G) ∧
    RadialMode Q e o K U V r t k o e o o o ∧
    (∀ l, (∃ a b c d, RadialMode Q e o K U V r t k l a b c d) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
    (∀ l, (∃ b c d, RadialMode Q e o K U V r t k l e b c d) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ∧
    (∀ l a b c d, RadialMode Q e o K U V r t k l a b c d →
      ((¬ SameRow Q a o) ∧ ∃ B C D, RadialMode Q e o K U V r t k l e B C D ∧
        am_mul Q e o a B b ∧ am_mul Q e o a C c ∧ am_mul Q e o a D d) ∧
      ∀ A E F G, FluxAction Q e o U V r t k a b c d A E F G →
        ∀ q y z, RayValue Q e o q a b c d y → RayValue Q e o q A E F G z → am_mul Q e o l y z) ∧
    ∀ l z b c d B C D, RadialMode Q e o K U V r t k l e b c d →
      RadialMode Q e o K U V r t k z e B C D →
      (SameRow Q l z ↔ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) ∧
      (SameRow Q b B → SameRow Q l z) := by
  have bridge : ∀ {l b c d}, RadialMode Q e o K U V r t k l e b c d ↔ RadialFlux Q e o r t k l b c d :=
    fun {_ _ _ _} => particle_mode_unit w kc lp two three four third twice unit inv
  have exactTest : ∀ l, (∃ b c d, RadialMode Q e o K U V r t k l e b c d) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l := by
    intro l
    refine Iff.trans ?_ (particle_channels w kc two three four)
    exact ⟨fun ⟨b,c,d,mode⟩ => ⟨b,c,d,bridge.mp mode⟩,
      fun ⟨b,c,d,flux⟩ => ⟨b,c,d,bridge.mpr flux⟩⟩
  refine ⟨fun _ _ _ _ ra rb rc rd => particle_action w two three four ru rv ra rb rc rd,
    bridge.mpr (particle_constant w two three four),?_,exactTest,?_,?_⟩
  · intro l
    constructor
    · rintro ⟨_,_,_,_,mode⟩
      obtain ⟨_,b,c,d,normal,_⟩ := particle_mode_normal w kc lp two three four third twice unit inv mode
      exact (exactTest l).mp ⟨b,c,d,normal⟩
    intro label
    obtain ⟨b,c,d,mode⟩ := (exactTest l).mpr label
    exact ⟨e,b,c,d,mode⟩
  · intro _ _ _ _ _ mode
    exact ⟨particle_mode_normal w kc lp two three four third twice unit inv mode,
      (particle_mode_chain w kc lp two three four third twice unit inv mode).2⟩
  intro l z b c d B C D left right
  have first := bridge.mp left
  have last := bridge.mp right
  have detect := particle_channel_label w first last
  refine ⟨⟨?_,fun eq => detect eq.1⟩,detect⟩
  intro eq
  have same : RadialFlux Q e o r t k z b c d :=
    ⟨particle_label_move w first.1 eq,particle_label_move w first.2.1 eq,
      particle_label_move w first.2.2.1 eq,particle_label_move w first.2.2.2 eq⟩
  exact particle_channel_unique w two three four same last

#print axioms particle_label_move
#print axioms particle_constant
#print axioms particle_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
