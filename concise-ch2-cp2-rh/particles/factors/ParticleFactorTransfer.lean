import ParticleFactorTest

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

/-- A section is unchanged by a relation precisely when every
    related pair gives matching rows. -/
theorem particle_factor_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    SectionMove R' H' H' ↔ ∀ x y i j, R' x y → H' x i → H' y j → SameRow Q i j := by
  constructor
  · exact fun move _ _ _ _ xy hi hj => particle_section_single w kc two three sh ((move xy _).mp hi) hj
  intro same x y xy i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := (particle_span w kc two three sh y).1
    exact particle_section_rows w kc sh hj (am_rev (same x y i j xy hi hj))
  intro hi
  obtain ⟨j,hj⟩ := (particle_span w kc two three sh x).1
  exact particle_section_rows w kc sh hj (same x y j i xy hj hi)

theorem particle_factor_transfer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (eq : ∀ x y i j p q, H' x i → H' y j → T' x p → T' y q →
      (SameRow Q i j ↔ SameRow Q p q)) :
    SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' := by
  have l := particle_factor_read w kc two three sh (R':=R')
  have r' := particle_factor_read w kc two three st (R':=R')
  constructor
  · rintro ⟨ck,move,back⟩
    refine ⟨ck,r'.mpr ?_,back⟩
    intro x y i j xy ti tj
    obtain ⟨p,hp⟩ := (particle_span w kc two three sh x).1
    obtain ⟨q,hq⟩ := (particle_span w kc two three sh y).1
    exact (eq x y p q i j hp hq ti tj).mp (l.mp move x y p q xy hp hq)
  rintro ⟨ck,move,back⟩
  refine ⟨ck,l.mpr ?_,back⟩
  intro x y i j xy hi hj
  obtain ⟨p,tp⟩ := (particle_span w kc two three st x).1
  obtain ⟨q,tq⟩ := (particle_span w kc two three st y).1
  exact (eq x y i j p q hi hj tp tq).mpr (r'.mp move x y p q xy tp tq)

/-- A nonzero scalar multiplier leaves the exact stabilizer unchanged. -/
theorem particle_factor_multiple (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (nz : ¬ SameRow Q a o) (ratio : SectionRatio Q e o H' T' a) :
    ∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' :=
  fun _ => particle_factor_transfer w kc two three sh st
    (fun x y i j p q hi hj tp tq => am_cancel w nz (ratio x i p hi tp) (ratio y j q hj tq))

/-- Adding back the origin value changes no motion comparison. -/
theorem particle_factor_translate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (shift : ∀ x y z, T' x y → H' x z → IntrinsicSum Q a y z) :
    ∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' := by
  intro R'
  refine particle_factor_transfer w kc two three sh st ?_
  intro x y i j p q hi hj tp tq
  have pi := shift x p i tp hi
  have qj := shift y q j tq hj
  exact ⟨(an_group w).cancel pi qj,
    fun pq => (an_group w).single ((ag_rows w am_refl pq am_refl).mp pi) qj⟩

#print axioms particle_factor_read
#print axioms particle_factor_transfer
#print axioms particle_factor_multiple
#print axioms particle_factor_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
