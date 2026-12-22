import ParticleFrame

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {F' G' : X → X → Prop} {e o f a b c d i j n l r t A B C D : X}

/-- Hold the first frame coordinate at the unit and vary the
    second. One tuple of coefficients describes every such reading. -/
def SectionChart (Q : X → X → Prop) (e o f : X) (F' : X → X → Prop) (a b c d : X) : Prop :=
  ∀ s x, FramePoint Q e o f x e s → ∃ z, F' x z ∧ RayValue Q e o s a b c d z

/-- Every scalar slope occurs on the chart. At each of four slopes
    the same section forces agreement of the two reported values. -/
theorem particle_chart_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (first : SectionChart Q e o f F' a b c d)
    (second : SectionChart Q e o f F' A B C D) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  have sample : ∀ s, Aligned Q e s →
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z := by
    intro s rs
    obtain ⟨x,point⟩ := particle_frame_make w am_unit rs
    obtain ⟨y,fy,left⟩ := first s x point
    obtain ⟨z,fz,right⟩ := second s x point
    have yz := particle_section_single w kc two three sec fy fz
    obtain ⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,gk⟩ := left
    exact ⟨z,⟨_,_,_,_,_,_,ss,tc,td,au,bv,sh,(ag_rows w am_refl am_refl yz).mp gk⟩,right⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨m,em,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ri := turn_axis w hi
  exact particle_interpolate w hi em ip (sample e am_unit)
    (sample m (az_diff_axis w am_unit (am_null w) em)) (sample i ri)
    (sample p (az_diff_axis w ri (am_null w) ip))

theorem particle_chart_add (w : rw_marked Q e o f M D₀ P)
    (first : SectionChart Q e o f F' a b c d)
    (second : SectionChart Q e o f G' A B C D)
    (aa : IntrinsicSum Q a A i) (bb : IntrinsicSum Q b B j)
    (cc : IntrinsicSum Q c C n) (dd : IntrinsicSum Q d D l) :
    SectionChart Q e o f (SectionAdd Q F' G') i j n l := by
  intro s x point
  obtain ⟨y,fy,left⟩ := first s x point
  obtain ⟨z,gz,right⟩ := second s x point
  obtain ⟨u,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  exact ⟨u,⟨y,z,fy,gz,yz⟩,particle_ray_add w left right aa bb cc dd yz⟩

theorem particle_chart_scale (w : rw_marked Q e o f M D₀ P)
    (first : SectionChart Q e o f F' a b c d)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    SectionChart Q e o f (SectionScale Q e o l F') A B C D := by
  intro s x point
  obtain ⟨y,fy,read⟩ := first s x point
  obtain ⟨z,ly,_⟩ := am_total w (ad_axis w la) y
  exact ⟨z,⟨y,fy,ly⟩,particle_ray_scale w read la lb lc ld ly⟩

theorem particle_chart_equiv (first : SectionChart Q e o f F' a b c d)
    (eq : Equivalent F' G') : SectionChart Q e o f G' a b c d := by
  intro s x point
  obtain ⟨z,fz,read⟩ := first s x point
  exact ⟨z,(eq x z).mp fz,read⟩

#print axioms SectionChart
#print axioms particle_chart_unique
#print axioms particle_chart_add
#print axioms particle_chart_scale
#print axioms particle_chart_equiv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
