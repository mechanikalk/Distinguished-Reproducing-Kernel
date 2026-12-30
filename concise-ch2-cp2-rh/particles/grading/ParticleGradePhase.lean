import ParticlePhaseGrade
import ParticleHalfGrade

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

/-- The four observed powers exhaust the live responses of one
    turn. A live member of any gain space supplies a live pure
    component in that very space. -/
theorem particle_phase_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ i u, Turn Q e o i →
        (LiveFamily Q o (fun F' => SectionSpan Q e o (fun _ => True) K F' ∧ SectionGain Q e o F' i u) ↔
          ∃ j, SectionOrder Q e o K j ∧ rpow_at Q e o i j u) := by
  intro i u hi
  constructor
  · intro live
    obtain ⟨j,F',x,z,⟨sec,gain⟩,power,hit,nz⟩ :=
      particle_space_live w kc lp two three (particle_gain_space w kc lp i u) live
    obtain ⟨y,ix,_⟩ := am_total w (turn_axis w hi) x
    obtain ⟨_,_,pow,vz,hy⟩ := power _ _ _ _ ix hit
    obtain ⟨_,uz,hy'⟩ := gain _ _ _ ix hit
    have eq := particle_section_single w kc two three sec hy hy'
    have vu := particle_action_cancel w nz (am_move w vz am_refl am_refl eq) uz
    exact ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,rpow_move w pow am_refl am_refl vu⟩
  rintro ⟨j,⟨F',sec,⟨x,z,hit,nz⟩,power⟩,pow⟩
  exact ⟨F',x,z,⟨sec,particle_power_gain w power pow⟩,hit,nz⟩

/-- Compare the two tests on each input graph. The affine
    multiplier is unique even at the zero eigenvalue. -/
theorem particle_grade_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normal : OperatorMode Q e o K L U t k t 𝓣) :
    ∀ i j u b, Turn Q e o i → SectionOrder Q e o K j →
        rpow_at Q e o i j u → (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) →
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (SectionGain Q e o F' i u ↔ SectionPower Q e o F' j) ∧
          (SectionPower Q e o F' j ↔ OperatorGain Q e o 𝓣 b F') := by
  intro i j u b hi order pow eq F' sec
  obtain ⟨c,_,unique,space⟩ := (particle_grade_spectrum w kc lp two three four third twice neg rt normal).1 j order
  have bc := unique b eq
  refine ⟨⟨fun gain => (particle_phase_grade w kc lp two three four hi order sec).mpr ⟨u,pow,gain⟩,
    fun power => particle_power_gain w power pow⟩,?_,?_⟩
  · intro power
    obtain ⟨G',out,probe⟩ := (space _).mpr ⟨sec,power⟩
    exact ⟨G',out,fun _ _ _ fy gz => am_move w (probe _ _ _ fy gz) (am_rev bc) am_refl am_refl⟩
  rintro ⟨G',out,probe⟩
  exact ((space _).mp ⟨G',out,fun _ _ _ fy gz => am_move w (probe _ _ _ fy gz) bc am_refl am_refl⟩).2

/-- The phase, its adjoint and the two opposite half readings
    are obtained together. Reversing the turn leaves the operator
    and the four subspaces unchanged. -/
theorem particle_grade_table (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normal : OperatorMode Q e o K L U t k t 𝓣) :
    ∀ i, Turn Q e o i → ∃ g p J W,
        IntrinsicSum Q e g o ∧ IntrinsicSum Q i p o ∧ am_star Q e o i p ∧
        IntrinsicSum Q J J e ∧ IntrinsicSum Q J W o ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (SectionGain Q e o F' i e ↔ OperatorGain Q e o 𝓣 e F') ∧
          (SectionGain Q e o F' i i ↔ OperatorGain Q e o 𝓣 J F') ∧
          (SectionGain Q e o F' i g ↔ OperatorGain Q e o 𝓣 o F') ∧
          (SectionGain Q e o F' i p ↔ OperatorGain Q e o 𝓣 W F') := by
  intro i hi
  obtain ⟨g',v,eg,iv,star,po,pe,pr,pt,_⟩ := particle_phase_values w two three hi
  have same := particle_grade_phase w kc lp two three four third twice neg rt normal i
  obtain ⟨_,I,J,N,W,unit,mode,_⟩ := normal
  obtain ⟨half,_,jw⟩ := particle_half_mode w kc lp two three four third twice neg rt unit mode am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,ww⟩ := (an_group w).reversible.toProbeSum.total W W
  have wg := an_unique w (raq_medial w jw jw half ww (zero o).1) eg
  have gt := az_rotate w (an_swap w eg) (an_swap w three) (zero r).1
  have spectrum := fun j => (particle_spectrum (j:=j) w kc two three).mpr
  refine ⟨g',v,J,W,eg,iv,star,half,jw,?_⟩
  intro F' sec
  have a := same o e e hi (spectrum o (.inl am_refl)) po ⟨r,two,(zero r).2⟩ F' sec
  have b := same e i J hi (spectrum e (.inr (.inl am_refl))) pe ⟨e,half,two⟩ F' sec
  have c := same r g' o hi (spectrum r (.inr (.inr (.inl am_refl)))) pr ⟨o,(zero o).1,(zero r).1⟩ F' sec
  have d := same t v W hi (spectrum t (.inr (.inr (.inr am_refl)))) pt
    ⟨g',(ag_rows w am_refl am_refl wg).mp ww,gt⟩ F' sec
  exact ⟨a.1.trans a.2,b.1.trans b.2,c.1.trans c.2,d.1.trans d.2⟩

#print axioms particle_phase_live
#print axioms particle_grade_phase
#print axioms particle_grade_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
