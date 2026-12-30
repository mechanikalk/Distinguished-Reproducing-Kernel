import ThermalPairHistory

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

/-- Each paired image reaches the full cell peak. Its strict
    increase and the new answer require no retention of input rows. -/
theorem thermal_pair_maximum (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∃ x r, RadiusPeak Q e o U' x r := by
  refine run (fun _ V' => ∃ x r, RadiusPeak Q e o V' x r) ?_ ?_
  · intro i iz
    have unit := ap_scalar w am_unit
    refine ⟨e,e,am_refl,unit,?_⟩
    intro y t ey yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w unit ey ey am_refl))
  rintro _ _ _ ⟨x,_,top⟩ _
  obtain ⟨d,s,_,xd,_,_,_,_,peak,_⟩ := thermal_output_peak w ee kc lp top
  exact ⟨d,s,.inl ⟨x,x,top.1,top.1,xd⟩,peak.2.1,
    fun y t hit yy => peak.2.2 y t (hit.elim Or.inl (fun h => .inr (.inl h))) yy⟩

theorem thermal_pair_labels (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∀ z, U' z → TableLabels K L z := by
  refine run (fun _ V' => ∀ z, V' z → TableLabels K L z) ?_ ?_
  · exact fun _ _ z ez => ⟨o,o,.inl ((kc _ _ _).mpr
      ((ac_move w am_refl am_refl ez).1 (ac_unit w (ap_zero w o)).1))⟩
  rintro _ _ _ _ _ z (⟨x,y,_,_,hit⟩|⟨x,y,_,_,hit⟩)
  · exact ⟨x,y,.inl hit⟩
  exact ⟨x,y,.inr hit⟩

/-- The new peak makes a previously unanswered test succeed.
    Every earlier row and hence every earlier test still occurs. -/
theorem thermal_pair_new_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    let V' := PairedOutputs Q e o K L U'
    (∀ z, U' z → V' z) ∧
    (∀ t, (∃ a, U' a ∧ LabelMate K L e a t) → ∃ a, V' a ∧ LabelMate K L e a t) ∧
    ∃ x m d s h t, RadiusPeak Q e o U' x m ∧ K x x d ∧
      (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e m h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
      RadiusPeak Q e o V' d s ∧ ro_less Q e o m s ∧ (∀ z, U' z → ¬ SameRow Q d z) ∧
      TableLabels K L t ∧ LabelMate K L e d t ∧ ¬ ∃ a, U' a ∧ LabelMate K L e a t := by
  intro V'
  have keep := (thermal_pair_keep w kc lp run).2
  obtain ⟨x,m,peak⟩ := thermal_pair_maximum w ee kc lp run
  obtain ⟨d,s,h,xd,matchD,em,cube,ds,high,ms,fresh⟩ := thermal_output_peak w ee kc lp peak
  have label : TableLabels K L d := ⟨x,x,.inl xd⟩
  obtain ⟨t,lt,dt⟩ := thermal_mate_total w ee kc lp label
  refine ⟨keep,?_,x,m,d,s,h,t,peak,xd,matchD,em,cube,ds,
    ⟨.inl ⟨x,x,peak.1,peak.1,xd⟩,high.2.1,
      fun y t hit yy => high.2.2 y t (hit.elim Or.inl (fun h => .inr (.inl h))) yy⟩,ms,fresh,lt,dt,?_⟩
  · rintro p ⟨a,ua,ap⟩
    exact ⟨a,keep a ua,ap⟩
  rintro ⟨a,ua,at'⟩
  exact fresh a ua (thermal_mate_single w ee kc lp label (thermal_pair_labels w kc run a ua) dt at')

#print axioms thermal_pair_maximum
#print axioms thermal_pair_labels
#print axioms thermal_pair_new_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
