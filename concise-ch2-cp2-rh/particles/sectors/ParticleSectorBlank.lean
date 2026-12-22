import ParticleAtoms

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

/-- A nonempty invariant space contains the blank section,
    which has every attainable scaling law. -/
theorem particle_space_blank (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (cj : rc_count Q e o j) :
    ∃ G', 𝒮 G' ∧ PowerSpace Q e o K j G' ∧ ∀ x, G' x o := by
  let G' := SectionScale Q e o o F'
  have gg : 𝒮 G' := space.2.1.1 _ _ (am_null w) mem
  have blank : ∀ x, G' x o := by
    intro x
    obtain ⟨_,hit⟩ := (particle_span w kc two three (space.1 _ mem) x).1
    exact ⟨_,hit,am_zero_left⟩
  have sec := space.1 _ gg
  refine ⟨G',gg,⟨sec,?_⟩,blank⟩
  intro s x y z sx hit
  obtain ⟨p,rp,pow,_⟩ := rpow_total w (ad_axis w sx) cj
  have oz := particle_section_single w kc two three sec (blank x) hit
  exact ⟨p,o,pow,am_move w (am_zero_right w rp) am_refl oz am_refl,blank y⟩

/-- Four explicit slope observations suffice to find a live value
    or identify the entire homogeneous graph with a blank section. -/
theorem particle_space_test (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (order : SectionOrder Q e o K j)
    (member : PowerSpace Q e o K j F') (test : PowerSpace Q e o K j G')
    (blank : ∀ x, G' x o) :
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∨ Equivalent F' G' := by
  obtain ⟨a,b,c,d,_,_,_,_,chart,_,same⟩ :=
    particle_chart_complete w kc two three four order member.1 member.2
  have check : ∀ s, Aligned Q e s →
      (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∨
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s o o o o z := by
    intro s rs
    obtain ⟨x,pt⟩ := particle_frame_make w am_unit rs
    obtain ⟨z,hit,ray⟩ := chart s x pt
    rcases ro_cases w z with zo|nz
    · obtain ⟨_,ss,_⟩ := am_total w rs s
      have po := am_zero_right w (am_closed w ss rs)
      have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
      exact .inr ⟨z,ray,_,o,o,o,o,o,ss,po,po,zero,zero,am_zero_right w rs,
        (rc_add_zero w am_refl).mpr (am_rev zo)⟩
    exact .inl ⟨x,z,hit,nz⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨m,em,_⟩ := (an_group w).inverse e
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ri := turn_axis w hi
  rcases check e am_unit with live|a₀
  · exact .inl live
  rcases check m (az_diff_axis w am_unit (am_null w) em) with live|a₁
  · exact .inl live
  rcases check i ri with live|a₂
  · exact .inl live
  rcases check p (az_diff_axis w ri (am_null w) ip) with live|a₃
  · exact .inl live
  have flat : SectionChart Q e o f G' o o o o := particle_flat_chart w (fun _ x _ => blank x)
  exact .inr ((same G' test.1 test.2 o o o o flat).mpr (particle_interpolate w hi em ip a₀ a₁ a₂ a₃))

#print axioms particle_space_blank
#print axioms particle_space_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
