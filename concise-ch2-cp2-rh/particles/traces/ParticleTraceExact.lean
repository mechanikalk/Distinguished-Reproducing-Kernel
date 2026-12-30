import ParticleTraceRestrict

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

/-- Neither the test nor the resulting split distinguishes an ordering
    of the two motions. -/
theorem particle_trace_reverse (w : rw_marked Q e o f M D₀ P) :
    TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p :=
  ⟨fun h x y z a b c d xy xz fa fb fc bc => h x z y a c b d xz xy fa fc fb (an_swap w bc),
    fun h x y z a b c d xy xz fa fb fc bc => h x z y a c b d xz xy fa fc fb (an_swap w bc)⟩

theorem particle_trace_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (all : ∀ p, (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) →
      ∃ J', SectionSpan Q e o (fun _ => True) K J' ∧ J' x e ∧ TraceGain Q e o R' S' J' p) :
    ∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
        (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
        (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) := by
  intro p
  constructor
  · rintro ⟨J',sj,⟨y,z,jy,live⟩,gain⟩
    exact particle_trace_only w kc lp two three neg opp ck dk back inv sj gain jy live
  intro allowed
  obtain ⟨J',sj,jx,gain⟩ := all p allowed
  exact ⟨J',sj,⟨x,e,jx,am_one_live w⟩,gain⟩

theorem particle_trace_row (w : rw_marked Q e o f M D₀ P)
    (gain : TraceGain Q e o R' S' F' p) (ap : SameRow Q a p) :
    TraceGain Q e o R' S' F' a :=
  fun x y z i j k l xy xz fi fj fk jk =>
    am_move w (gain x y z i j k l xy xz fi fj fk jk) (am_rev ap) am_refl am_refl

#print axioms particle_trace_reverse
#print axioms particle_trace_exact
#print axioms particle_trace_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
