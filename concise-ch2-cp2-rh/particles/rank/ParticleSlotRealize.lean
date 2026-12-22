import ParticleBlockRealize
import ParticleBlockChart
import ParticleSlots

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

theorem particle_power_rows (w : rw_marked Q e o f M D₀ P) (power : SectionPower Q e o F' i)
    (ij : SameRow Q i j) : SectionPower Q e o F' j := by
  intro s x y z sx fx
  obtain ⟨_,_,sp,pz,fy⟩ := power _ _ _ _ sx fx
  exact ⟨_,_,rpow_move w sp am_refl ij am_refl,pz,fy⟩

/-- Starting from an order-zero column and multiplying it by the
    given scalar realizes the constant reading, including zero. -/
theorem particle_constant_section (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (ra : Aligned Q e a) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' o ∧ SectionChart Q e o f F' a o o o := by
  let F' := SectionScale Q e o a (fun x z => K x o z)
  have sec : SectionSpan Q e o (fun _ => True) K F' := fun _ col mul add eq =>
    mul _ _ ra (particle_column Q e o K o _ col mul add eq)
  have hit : ∀ x, F' x a := fun x =>
    ⟨e,(kc _ _ _).mpr (ac_unit w (ap_null w (ra_origin w) x)).1,am_one_right w ra⟩
  have fixed : ∀ x z, F' x z → SameRow Q a z :=
    fun x _ hz => particle_section_single w kc two three sec (hit x) hz
  refine ⟨F',sec,?_,particle_constant_chart w kc two three sec fixed⟩
  intro s x y z sx hz
  exact ⟨e,a,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl (fixed x z hz) am_refl,hit y⟩

/-- All independently assigned scalar values on the reported slots
    are attained. Different names for the same blank row work too. -/
theorem particle_slots_realize (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (slots : ReportSlots Q e o r t j a b c d) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j ∧ SectionChart Q e o f F' a b c d := by
  obtain ⟨s₀,s₁,s₂,_⟩ := particle_slots (j:=j) (a:=a) (b:=b) (c:=c) (d:=d) w two three four
  obtain ⟨one,second,last⟩ := particle_block_realize w kc two three
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · obtain ⟨bo,co,do'⟩ := (s₀ jo).mp slots
    obtain ⟨F',sec,power,chart⟩ := particle_constant_section w kc two three ra
    exact ⟨F',sec,particle_power_rows w power (am_rev jo),
      particle_chart_rows w chart ⟨am_refl,am_rev bo,am_rev co,am_rev do'⟩⟩
  · obtain ⟨co,do'⟩ := (s₁ je).mp slots
    obtain ⟨F',sec,power,fit⟩ := one a b ra rb
    have chart := (particle_block_chart (c:=o) (d:=o) w).1 fit
    exact ⟨F',sec,particle_power_rows w power (am_rev je),
      particle_chart_rows w chart ⟨am_refl,am_refl,am_rev co,am_rev do'⟩⟩
  · obtain ⟨F',sec,power,fit⟩ := second a b c ra rb rc
    have chart := (particle_block_chart (d:=o) w).2.1 fit
    exact ⟨F',sec,particle_power_rows w power (am_rev jr),
      particle_chart_rows w chart ⟨am_refl,am_refl,am_refl,am_rev ((s₂ jr).mp slots)⟩⟩
  obtain ⟨F',sec,power,fit⟩ := last a b c d ra rb rc rd
  exact ⟨F',sec,particle_power_rows w power (am_rev jt),(particle_block_chart w).2.2 fit⟩

#print axioms particle_power_rows
#print axioms particle_constant_section
#print axioms particle_slots_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
