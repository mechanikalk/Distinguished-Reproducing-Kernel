import ParticleMetricHermitian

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

/-- Testing against the quadratic columns detects every point value.
    Conversely a section vanishing everywhere agrees with its zero
    multiple, whose pairing is zero against any quadratic section. -/
theorem particle_metric_separation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H') :
    (∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o := by
  constructor
  · intro test x
    obtain ⟨I',col,_⟩ := particle_metric_column w kc two three x
    exact particle_metric_reproduce w kc lp two three col (test I' col.1)
  intro zero I' pi
  obtain ⟨a,value⟩ := all H' I' ph pi
  have eq : Equivalent (SectionScale Q e o o H') H' := by
    intro x b
    constructor
    · rintro ⟨c,_,cb⟩
      exact particle_section_rows w kc ph.1 (zero x) (am_congr w am_zero_left cb am_refl am_refl)
    intro hb
    exact ⟨o,zero x,am_move w am_zero_left am_refl am_refl
      (particle_section_single w kc two three ph.1 (zero x) hb)⟩
  exact particle_metric_move (particle_metric_scale value am_zero_left) eq am_refl

/-- The three point readings of the first section are the coefficients
    for its pairing against any second section with the given values. -/
theorem particle_metric_expansion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_two : IntrinsicSum Q e e r) (_three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (hx : H' x a) (hy : H' y b) (hz : H' z c)
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')
    (hu : ColumnPair Q e o K r U' I' i) (hv : ColumnPair Q e o K r V' I' j)
    (hw : ColumnPair Q e o K r W' I' k)
    (ai : am_mul Q e o a i p) (bj : am_mul Q e o b j q) (ck : am_mul Q e o c k s)
    (qs : IntrinsicSum Q q s v) (sum : IntrinsicSum Q p v u) :
    ColumnPair Q e o K r H' I' u := by
  obtain ⟨_,_,_,_,eq⟩ := synth a b c (particle_section_aligned w kc ph.1 hx)
    (particle_section_aligned w kc ph.1 hy) (particle_section_aligned w kc ph.1 hz)
  have combined := particle_metric_add (particle_metric_scale hu ai)
    (particle_metric_add (particle_metric_scale hv bj) (particle_metric_scale hw ck) qs) sum
  exact particle_metric_move combined (eq H' ph hx hy hz) am_refl

#print axioms particle_metric_separation
#print axioms particle_metric_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
