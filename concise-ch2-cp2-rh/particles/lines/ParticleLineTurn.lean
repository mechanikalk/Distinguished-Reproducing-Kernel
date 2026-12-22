import ParticleLineRead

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

theorem particle_line_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i)
    (index : SectionOrder Q e o K n) (pow : rpow_at Q e o i n h) :
    MotionGain Q e o R' F' h ↔
      (¬ SameRow Q a o → SameRow Q o n) ∧
      (¬ SameRow Q b o → SameRow Q e n) ∧
      (¬ SameRow Q c o → SameRow Q r n) ∧
      (¬ SameRow Q d o → SameRow Q t n) := by
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have pair : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have cube : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
  have read := particle_line_coeff w kc lp two three four order sf chart kr lr fix phase (rpow_axis w pow)
  have same : ∀ {m}, SectionOrder Q e o K m → (rpow_at Q e o i m h ↔ SameRow Q m n) :=
    fun {_} found => ⟨fun hit => (particle_phase_distinct w kc two three turn found index hit pow).mp am_refl,
      fun mn => rpow_move w pow am_refl (am_rev mn) am_refl⟩
  constructor
  · intro gain
    obtain ⟨aa,bb,cc,dd⟩ := read.mp gain
    exact ⟨fun h => (same zero).mp (aa h),fun h => (same one).mp (bb h),
      fun h => (same pair).mp (cc h),fun h => (same cube).mp (dd h)⟩
  rintro ⟨aa,bb,cc,dd⟩
  exact read.mpr ⟨fun h => (same zero).mpr (aa h),fun h => (same one).mpr (bb h),
    fun h => (same pair).mpr (cc h),fun h => (same cube).mpr (dd h)⟩

theorem particle_line_quarter (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (turn : Turn Q e o i) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' i := by
  obtain ⟨p,_,star,_⟩ := am_star_total w (turn_axis w turn)
  exact particle_line_realize w kc lp ⟨p,star,(turn_star w turn star).2⟩

/-- A proposed weight can be checked with a single quarter turn.
    The chart test only refers to the location of nonblank entries. -/
theorem particle_line_support (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (index : SectionOrder Q e o K n) :
    AxisWeight Q e o K L n F' ↔
      (¬ SameRow Q a o → SameRow Q o n) ∧
      (¬ SameRow Q b o → SameRow Q e n) ∧
      (¬ SameRow Q c o → SameRow Q r n) ∧
      (¬ SameRow Q d o → SameRow Q t n) := by
  constructor
  · intro weight
    obtain ⟨i,turn⟩ := turn_exists w
    obtain ⟨R',kr,lr,fix,phase⟩ := particle_line_quarter w kc lp turn
    obtain ⟨_,pow,gain⟩ := weight R' kr lr fix i phase
    exact (particle_line_turn w kc lp two three four order sf chart kr lr fix turn phase index pow).mp gain
  rintro ⟨aa,bb,cc,dd⟩ R' kr lr fix s phase
  obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  have count := ((particle_order_range w kc two three four).mp index).1
  obtain ⟨h,rh,pow,_⟩ := rpow_total w (ad_axis w unit) count
  exact ⟨h,pow,(particle_line_coeff w kc lp two three four order sf chart kr lr fix phase rh).mpr
    ⟨fun x => rpow_move w pow am_refl (am_rev (aa x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (bb x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (cc x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (dd x)) am_refl⟩⟩

#print axioms particle_line_turn
#print axioms particle_line_quarter
#print axioms particle_line_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
