import ParticleLineRatio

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

theorem particle_line_measure (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i)
    (sec : SectionSpan Q e o (fun _ => True) K F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (whole : SectionGain Q e o F' i u) (gain : MotionGain Q e o R' F' h) :
    ∃ j n, SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ∧
      rpow_at Q e o i j u ∧ rpow_at Q e o i n h ∧
      PowerSpace Q e o K j F' ∧ AxisWeight Q e o K L n F' := by
  obtain ⟨x,z,fx,nz⟩ := live
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i u turn).mp
    ⟨F',x,z,⟨sec,whole⟩,fx,nz⟩
  have sf : PowerSpace Q e o K j F' :=
    ⟨sec,(particle_phase_grade w kc lp two three four turn order sec).mpr ⟨u,pow,whole⟩⟩
  obtain ⟨n,cn,rep,hn,weight⟩ :=
    particle_line_detect w kc lp two three four order sf ⟨x,z,fx,nz⟩ kr lr fix turn phase gain
  exact ⟨j,n,order,cn,rep,pow,hn,sf,weight⟩

/-- Start with two measured responses on an arbitrary nonblank
    section. Neither homogeneity nor a projection index is assumed. -/
theorem particle_line_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i)
    (sec : SectionSpan Q e o (fun _ => True) K F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    (∃ u h, SectionGain Q e o F' i u ∧ MotionGain Q e o R' F' h) ↔ ∃ j n, SectionOrder Q e o K j ∧ PowerSpace Q e o K j F' ∧
      rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F' := by
  constructor
  · rintro ⟨u,h,whole,gain⟩
    obtain ⟨j,n,order,cn,rep,_,_,sf,weight⟩ :=
      particle_line_measure w kc lp two three four kr lr fix turn phase sec live whole gain
    exact ⟨j,n,order,sf,cn,rep,weight⟩
  rintro ⟨j,n,order,sf,_,_,weight⟩
  obtain ⟨u,_,whole⟩ := (particle_phase_grade w kc lp two three four turn order sec).mp sf.2
  obtain ⟨h,_,gain⟩ := weight R' kr lr fix i phase
  exact ⟨u,h,whole,gain⟩

/-- Read the actual pair of scalars, with existence and uniqueness
    of the section line at fixed scalars. -/
theorem particle_line_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i)
    (u h : X) :
    (LiveFamily Q o (fun F' => SectionSpan Q e o (fun _ => True) K F' ∧
      SectionGain Q e o F' i u ∧ MotionGain Q e o R' F' h) ↔
      ∃ j n, SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ∧
      rpow_at Q e o i j u ∧ rpow_at Q e o i n h) ∧
    ∀ F' G', SectionSpan Q e o (fun _ => True) K F' →
      (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      SectionGain Q e o F' i u → MotionGain Q e o R' F' h →
      SectionSpan Q e o (fun _ => True) K G' → SectionGain Q e o G' i u →
      MotionGain Q e o R' G' h → ∃ l, SectionRatio Q e o F' G' l ∧ ∀ p, SectionRatio Q e o F' G' p → SameRow Q p l := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨F',x,z,⟨sec,whole,gain⟩,fx,nz⟩
    obtain ⟨j,n,order,cn,rep,pow,hn,_⟩ := particle_line_measure w kc lp two three four kr lr fix turn phase sec ⟨x,z,fx,nz⟩ whole gain
    exact ⟨j,n,order,cn,rep,pow,hn⟩
  · rintro ⟨j,n,order,cn,rep,pow,hn⟩
    obtain ⟨_,F',sf,⟨x,z,fx,nz⟩,weight⟩ :=
      (particle_line_reports w kc lp two three four order n).mp ⟨cn,rep⟩
    obtain ⟨_,pow',gain⟩ := weight R' kr lr fix i phase
    exact ⟨F',x,z,⟨sf.1,particle_power_gain w sf.2 pow,fun a b c d ab ac bd =>
      am_move w (gain a b c d ab ac bd) (rpow_unique w pow' hn) am_refl am_refl⟩,fx,nz⟩
  intro F' G' sec live whole gain sec' whole' gain'
  obtain ⟨j,n,order,cn,rep,pow,hn,sf,weight⟩ := particle_line_measure w kc lp two three four kr lr fix turn phase sec live whole gain
  have index := ((particle_line_reports w kc lp two three four order n).mp ⟨cn,rep⟩).1
  have sg : PowerSpace Q e o K j G' :=
    ⟨sec',(particle_phase_grade w kc lp two three four turn order sec').mpr ⟨u,pow,whole'⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,chart,_⟩ := particle_chart_complete w kc two three four order sg.1 sg.2
  have support := (particle_line_turn w kc lp two three four order sg chart kr lr fix turn phase index hn).mp gain'
  exact particle_line_ratio w kc lp two three four order sf sg live index weight
    ((particle_line_support w kc lp two three four order sg chart index).mpr support)

#print axioms particle_line_measure
#print axioms particle_line_joint
#print axioms particle_line_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
