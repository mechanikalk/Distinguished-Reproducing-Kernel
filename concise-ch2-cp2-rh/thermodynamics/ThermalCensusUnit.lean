import ThermalShellStepCounts

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Equality of the cumulative upper readings detects the form
    diagonal. Every strict gap has a positive quotient measurement. -/
theorem thermal_census_separate (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h p d c j) (other : ShellRow Q e o K L y H q E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (ag : SameRow Q A G) : SameRow Q h H := by
  rcases ro_total w (ro_self w (compact_positive w row.1).1)
    (ro_self w (compact_positive w other.1).1) with eq|lt|gt
  · exact eq
  · obtain ⟨⟨W,pw,hit,_⟩,read⟩ := thermal_weight_iff w kc lp two three eu sy rb row other first last lt
    exact False.elim (ro_strict w ⟨W,pw,(read W).mp hit⟩ ag)
  obtain ⟨⟨W,pw,hit,_⟩,read⟩ := thermal_weight_iff w kc lp two three eu sy rb other row last first gt
  exact False.elim (ro_strict w ⟨W,pw,(read W).mp hit⟩ (am_rev ag))

/-- Vary the upper endpoint over all actual shells. The corrected
    interval matches the measured pair reading exactly at unit spacing.
    No comparison of curvatures is required of the trial endpoint. -/
theorem thermal_census_unit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (row : ShellRow Q e o K L x h p d c j) (first : StepLoss Q e o d c Y B A F)
    (zz : ap_value Q e o z z n) (other : ShellRow Q e o K L z k t E C J) :
    (∃ g, ShellWeight Q e o K L Y B h d j k g ∧ IntrinsicSum Q g b c) ↔ SameRow Q n h := by
  obtain ⟨H,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨y,q,D',C',J',_,next⟩ := thermal_curve_at w kc lp (compact_positive w row.1).1 (an_swap w he)
  obtain ⟨_,G,N,_,last,_⟩ := thermal_raw_shell w kc lp two three eu sy rb next
  obtain ⟨_,⟨W,_,read,aw⟩,test,_⟩ := thermal_shell_step_counts w kc lp two three eu sy rb ra sb
    row next first last he
  have en := (shell_equations (m:=o) w zz).1.mp other.1
  have wb := (test W).mp read
  constructor
  · rintro ⟨g,measure,gb⟩
    obtain ⟨_,R,S,_,finalLoss,_⟩ := thermal_raw_shell w kc lp two three eu sy rb other
    have rg' := thermal_weight_end w kc lp row other first finalLoss measure
    have gw := (an_group w).cancel (an_swap w gb) (an_swap w wb) am_refl
    have rg := (an_group w).single ((ag_rows w am_refl gw am_refl).mp rg') aw
    have kh := thermal_census_separate w kc lp two three eu sy rb other next finalLoss last rg
    exact (an_group w).cancel ((ag_rows w am_refl am_refl kh).mp en) (an_swap w he) am_refl
  intro nh
  have kh := (an_group w).single ((ag_rows w am_refl nh am_refl).mp en) (an_swap w he)
  obtain ⟨y',l,v,f',g',i,p',q',m',n',step,hl,loss,dp,jq,mn⟩ := read
  exact ⟨W,⟨y',l,v,f',g',i,p',q',m',n',step,am_move w hl am_refl am_refl (am_rev kh),
    loss,dp,jq,mn⟩,wb⟩

#print axioms thermal_census_separate
#print axioms thermal_census_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
