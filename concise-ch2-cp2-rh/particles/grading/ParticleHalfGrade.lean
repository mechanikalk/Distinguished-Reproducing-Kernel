import ParticleGradeSpace
import ParticleGradeSelection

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

/-- The unit and the measured half determine the increment.
    No division operation or outside rational constants occur. -/
theorem particle_grade_step (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (half : IntrinsicSum Q J J e)
    (jd : IntrinsicSum Q J d o) : IntrinsicSum Q d d g ∧ ¬ SameRow Q d o := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨v,dd⟩ := group.reversible.toProbeSum.total d d
  have vg := an_unique w (raq_medial w jd jd half dd (zero o).1) neg
  refine ⟨(ag_rows w am_refl am_refl vg).mp dd,?_⟩
  intro dz
  have jo := (rc_add_zero w dz).mp jd
  exact am_one_live w (group.single ((ag_rows w jo jo am_refl).mp half) (zero o).1)

/-- The double of the reading and the input order add to two.
    Cancellation gives uniqueness on rows, including at zero. -/
theorem particle_grade_double (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o)
    (dd : IntrinsicSum Q d d g) (dj : am_mul Q e o d j a) (ea : IntrinsicSum Q e a b) :
    (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧ ∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨p,gj,_⟩ := am_total w (az_diff_axis w am_unit (am_null w) neg) j
  have aa := ad_right w group dd dj dj gj
  have jp := ad_right w group neg am_one_left gj am_zero_left
  obtain ⟨v,bb⟩ := group.reversible.toProbeSum.total b b
  have rp := raq_medial w ea ea two aa bb
  have vj := particle_regroup w rp (an_swap w jp) (zero r).2
  refine ⟨⟨v,bb,vj⟩,?_⟩
  rintro c ⟨u,cc,uj⟩
  have uv := group.cancel (an_swap w uj) (an_swap w vj) am_refl
  exact (am_cancel w (ri_two_live w two) ((ri_double w two).mpr cc) ((ri_double w two).mpr bb)).mpr uv

/-- Actual eigenspaces on the full section span. Every live
    eigenvalue occurs in this list, and every admitted order
    supplies its entire eigenspace. -/
theorem particle_grade_spectrum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normal : OperatorMode Q e o K L U t k t 𝓣) :
    (∀ j, SectionOrder Q e o K j → ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') ∧
      ∀ b, LiveFamily Q o (OperatorGain Q e o 𝓣 b) ↔
        ∃ j, SectionOrder Q e o K j ∧ ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r := by
  obtain ⟨op,I,J,N,W,unit,mode,test⟩ := normal
  have weights := (particle_operator_lift w kc lp two three four unit mode).2 _ op test
  obtain ⟨d,steps⟩ :=
    (particle_affine_mode w kc lp two three four third twice neg rt unit mode).1.mpr (.inr am_refl)
  obtain ⟨half,no,_⟩ := particle_half_mode w kc lp two three four third twice neg rt unit mode am_refl
  have jd := (ag_rows w am_refl am_refl no).mp steps.2.1
  obtain ⟨dd,nd⟩ := particle_grade_step w neg half jd
  have readings : (∀ j, SectionOrder Q e o K j → ∃ b, (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r) ∧
        (∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v j r) → SameRow Q c b) ∧
        ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F') := by
    intro j order
    obtain ⟨a,dj,_⟩ := am_total w (az_diff_axis w mode.1 mode.2.1 steps.1) j
    obtain ⟨b,ea⟩ := (an_group w).reversible.toProbeSum.total e a
    obtain ⟨eq,unique⟩ := particle_grade_double w two neg dd dj ea
    exact ⟨b,eq,unique,particle_multiplier_grade w kc lp two three four mode.1 mode.2.1
      mode.2.2.1 mode.2.2.2.1 unit steps nd op weights order dj ea⟩
  refine ⟨readings,?_⟩
  intro b
  constructor
  · intro live
    have space := particle_multiplier_space w op b
    obtain ⟨j,F',x,y,gain,power,fy,ny⟩ := particle_space_live w kc lp two three space live
    obtain ⟨a,dj,ea⟩ := particle_multiplier_at w kc lp two three mode.1 mode.2.1 mode.2.2.1
      mode.2.2.2.1 unit steps weights power fy ny gain
    exact ⟨j,⟨F',space.1 _ gain,⟨x,y,fy,ny⟩,power⟩,(particle_grade_double w two neg dd dj ea).1⟩
  rintro ⟨j,order,eq⟩
  obtain ⟨c,_,unique,same⟩ := readings j order
  have cb := am_rev (unique b eq)
  obtain ⟨F',sec,⟨x,y,fy,ny⟩,power⟩ := order
  obtain ⟨G',out,probe⟩ := (same F').mpr ⟨sec,power⟩
  exact ⟨F',x,y,⟨G',out,fun _ _ _ fz gu => am_move w (probe _ _ _ fz gu) cb am_refl am_refl⟩,fy,ny⟩

#print axioms particle_grade_step
#print axioms particle_grade_double
#print axioms particle_grade_spectrum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
