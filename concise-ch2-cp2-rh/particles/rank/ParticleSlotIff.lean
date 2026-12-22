import ParticleChartComplete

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

/-- The proposed four readings are the chart of a section of
    the given order exactly when they are scalar and every live
    reading indexes a report attained on the matching shell. -/
theorem particle_slot_iff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) :
    (∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' j ∧ SectionChart Q e o f F' a b c d) ↔
      Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ ReportSlots Q e o r t j a b c d := by
  constructor
  · rintro ⟨F',sec,power,read⟩
    obtain ⟨_,_,_,_,ra,rb,rc,rd,chart,⟨s₀,s₁,s₂,s₃⟩,_⟩ :=
      particle_chart_complete w kc two three four order sec power
    obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three sec chart read
    have move : ∀ {x y}, Aligned Q e x → SameRow Q x y → Aligned Q e y := by
      intro x y rx eq
      exact ad_axis w (am_move w (am_one_right w rx) eq am_refl am_refl)
    exact ⟨move ra aa,move rb bb,move rc cc,move rd dd,
      fun h => s₀ (fun eq => h (am_trans (am_rev aa) eq)),
      fun h => s₁ (fun eq => h (am_trans (am_rev bb) eq)),
      fun h => s₂ (fun eq => h (am_trans (am_rev cc) eq)),
      fun h => s₃ (fun eq => h (am_trans (am_rev dd) eq))⟩
  rintro ⟨ra,rb,rc,rd,slots⟩
  exact particle_slots_realize w kc two three four order ra rb rc rd slots

/-- Coefficient addition is the actual section sum. -/
theorem particle_slot_add (w : rw_marked Q e o f M D₀ P)
    (sec : SectionSpan Q e o (fun _ => True) K F') (power : SectionPower Q e o F' h)
    (first : SectionChart Q e o f F' a b c d)
    (sec' : SectionSpan Q e o (fun _ => True) K G') (power' : SectionPower Q e o G' h)
    (second : SectionChart Q e o f G' A B C D)
    (aa : IntrinsicSum Q a A i) (bb : IntrinsicSum Q b B j)
    (cc : IntrinsicSum Q c C n) (dd : IntrinsicSum Q d D l) :
    SectionSpan Q e o (fun _ => True) K (SectionAdd Q F' G') ∧ SectionPower Q e o (SectionAdd Q F' G') h ∧
      SectionChart Q e o f (SectionAdd Q F' G') i j n l := by
  refine ⟨fun _ col mul add eq => add _ _ (sec _ col mul add eq) (sec' _ col mul add eq),
    ?_,particle_chart_add w first second aa bb cc dd⟩
  rintro s x y z sx ⟨m,p,fm,gp,mp⟩
  obtain ⟨u,_,su,um,fy⟩ := power _ _ _ _ sx fm
  obtain ⟨_,_,sv,vp,gy⟩ := power' _ _ _ _ sx gp
  obtain ⟨v,uz,_⟩ := am_total w (ad_axis w um) z
  exact ⟨u,v,su,uz,_,_,fy,gy,ag_distrib w mp um
    (am_move w vp (rpow_unique w sv su) am_refl am_refl) uz⟩

/-- Scalar multiplication of the coefficients comes from applying
    one and the same multiplier to the section at every point. -/
theorem particle_slot_scale (w : rw_marked Q e o f M D₀ P)
    (sec : SectionSpan Q e o (fun _ => True) K F') (power : SectionPower Q e o F' h)
    (first : SectionChart Q e o f F' a b c d)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    SectionSpan Q e o (fun _ => True) K (SectionScale Q e o l F') ∧ SectionPower Q e o (SectionScale Q e o l F') h ∧
      SectionChart Q e o f (SectionScale Q e o l F') A B C D := by
  refine ⟨fun _ col mul add eq => mul l _ (ad_axis w la) (sec _ col mul add eq),
    ?_,particle_chart_scale w first la lb lc ld⟩
  rintro s x y z sx ⟨m,fm,lm⟩
  obtain ⟨u,v,su,um,fy⟩ := power _ _ _ _ sx fm
  obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
  exact ⟨u,_,su,uz,v,fy,raq_cross w um lm uz⟩

#print axioms particle_slot_iff
#print axioms particle_slot_add
#print axioms particle_slot_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
