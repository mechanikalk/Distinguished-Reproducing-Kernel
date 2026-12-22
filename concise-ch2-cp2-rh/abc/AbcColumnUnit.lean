import AbcColumnMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k n p r t u v x y z : X}

/-- One positive input before all turns and all selected heights.
    Read the return against the unit in the view of each height. -/
def AbcColumnUnit (Q : X → X → Prop) (e o : X) (T : X → Prop) : Prop :=
  ∃ x, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    ∀ i n, Turn Q e o i → AbcColumnMotion Q e i x n →
      ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → CongruentCount Q e o c e n

/-- A column at u gives the input u. In the reverse direction
    use a column touched by the positive gap from the unit. -/
theorem abc_column_unit (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔ AbcColumnUnit Q e o T := by
  constructor
  · rintro ⟨v,col⟩
    obtain ⟨x,hx,xv⟩ := col.1
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    refine ⟨x,hx,fun xo => (am_is_zero w).mpr xo v xv,?_⟩
    intro i n hi ret c hc nc sel
    have ae := ((abc_column_motion w hi hx xx).2 n).mp ret
    have cx := (abc_common_column_read w hx xv).mp col c hc nc sel
    obtain ⟨q,hq,cq⟩ := cd_trans w cx (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
    exact residue_add_multiple w (count_one w) hc nc hq cq (an_swap w ae)
  rintro ⟨x,hx,nx,all⟩
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨⟨n,ret⟩,read⟩ := abc_column_motion w hi hx xx
  have ae := (read n).mp ret
  obtain ⟨v,av⟩ := (ag_classify w a).resolve_left
    (fun blank => aq_live w xx nx nx ((am_is_zero w).mp blank))
  refine ⟨v,(abc_common_column_read w ha av).mpr ?_⟩
  intro c hc nc sel
  exact residue_gap_dvd w hc ha (an_swap w ae) (all i n hi ret c hc nc sel)

/-- The actual power test stated using the same paired return at
    every selected height. No bound or arithmetic supplier is assumed. -/
theorem abc_column_identify (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
      AbcColumnUnit Q e o (AbcEarlyHeight Q e o k) := by
  refine (abc_common_test w).trans ⟨?_,?_⟩
  · exact fun all k hk nk => (abc_column_unit w _).mp (all k hk nk)
  exact fun all k hk nk => (abc_column_unit w _).mpr (all k hk nk)

#print axioms AbcColumnUnit
#print axioms abc_column_unit
#print axioms abc_column_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
