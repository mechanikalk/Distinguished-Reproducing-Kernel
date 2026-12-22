import ParticleSpan
import ParticleInterpolate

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

/-- A single displaced measurement agrees with a proposed reading. -/
def RaySample (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (x s a b c d : X) :=
  ∃ v z, am_mul Q e o s x v ∧ F' v z ∧ RayValue Q e o s a b c d z

theorem particle_sample (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (rs : Aligned Q e s) :
    RaySample Q e o F' x s a b c d := by
  obtain ⟨v,sx,_⟩ := am_total w rs x
  obtain ⟨z,fz⟩ := (particle_span w kc two three sec v).1
  exact ⟨v,z,sx,fz,law s v z sx fz⟩

theorem particle_sample_unique (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o)
    (law : RayLaw Q e o F' x a b c d)
    (read : RaySample Q e o F' x e A B C D ∧ RaySample Q e o F' x n A B C D ∧
      RaySample Q e o F' x i A B C D ∧ RaySample Q e o F' x p A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  have agree : ∀ {s}, RaySample Q e o F' x s A B C D →
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z := by
    rintro s ⟨v,z,sx,fz,hit⟩
    exact ⟨z,law s v z sx fz,hit⟩
  exact particle_interpolate w hi en ip (agree read.1) (agree read.2.1)
    (agree read.2.2.1) (agree read.2.2.2)

/-- Agreement on the four samples is equivalent to agreement on
    every scalar. Membership in the original column span supplies
    the extension from these tests to the whole ray. -/
theorem particle_samples (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o) :
    RayLaw Q e o F' x a b c d ↔
      RaySample Q e o F' x e a b c d ∧ RaySample Q e o F' x n a b c d ∧
      RaySample Q e o F' x i a b c d ∧ RaySample Q e o F' x p a b c d := by
  have ri := turn_axis w hi
  constructor
  · intro law
    have sample := fun s => particle_sample (s:=s) w kc two three sec law
    exact ⟨sample e am_unit,sample n (az_diff_axis w am_unit (am_null w) en),
      sample i ri,sample p (az_diff_axis w ri (am_null w) ip)⟩
  intro hit s y z sx fy
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨aa,bb,cc,dd⟩ := particle_sample_unique w hi en ip law hit
  obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := law s y z sx fy
  exact ⟨_,_,_,_,_,_,ss,am_move w tc am_refl cc am_refl,am_move w td am_refl dd am_refl,
    (ag_rows w aa am_refl am_refl).mp au,(ag_rows w bb am_refl am_refl).mp bv,sh,gk⟩

theorem particle_law_unique (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (other : RayLaw Q e o F' x A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  exact particle_sample_unique w hi en ip law ((particle_samples w kc two three sec hi en ip).mp other)

#print axioms RaySample
#print axioms particle_sample
#print axioms particle_sample_unique
#print axioms particle_samples
#print axioms particle_law_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
