import AbcLateStage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C E F H I J K L R S T U V W Y Z : X}

def AbcLatePass (Q : X → X → Prop) (e o d h Y U a : X) : Prop :=
  ∀ t, rc_count Q e o t → Smaller Q e o t U → AbcLateStage Q e o d h Y U a t

/-- Compute a single least input at the first available index.
    Its divisibility decision suffices for this degree. -/
theorem abc_late_step_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hY : rc_count Q e o Y) (hU : rc_count Q e o U)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ht : rc_count Q e o t) :
    AbcLateStage Q e o d h Y U a t ∨ ¬ AbcLateStage Q e o d h Y U a t := by
  have pd := abc_leg_two_prime w two
  obtain ⟨r,dr,hr,nr,_⟩ := abc_power w pd.1 pd.2.1 ht
  rcases abc_order w hU hr with Ur|rU
  · left
    intro q _ _ _ _ _ _ dq qU
    obtain ⟨g,hg,Ug⟩ := Ur
    exact (read_no_back w qU ⟨g,hg,(ag_rows w am_refl am_refl (rpow_unique w dr dq)).mp Ug⟩).elim
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,rr⟩ := plus r r
  obtain ⟨i,hi⟩ := plus h e
  have hT := count_add w hr hr rr
  obtain ⟨l,hl,Ti⟩ := cd_mul w hT (rc_succ hh hi)
  have nl := aq_live w Ti (abc_add_live w hr hr nr rr) (roc_live w hh hi)
  obtain ⟨j,hj,jl⟩ := (rc_cases hl).resolve_left nl
  obtain ⟨W,_,YW,_⟩ := rpow_total w (cd_axis w hY) hT
  have hW := abc_power_count w hY YW
  obtain ⟨A,aA,hA,nA,_⟩ := abc_power w ha na hr
  obtain ⟨x,first⟩ := abc_first_exists w hj hW
  have test := (abc_late_stage w dr rU rr hi hj jl Ti YW aA).trans (abc_layer_read w hj hW first hA nA).symm
  rcases cd_decide w hA first.1 with yes|no
  · exact .inl (test.mpr yes)
  exact .inr (fun hit => no (test.mp hit))

theorem abc_late_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hY : rc_count Q e o Y) (hU : rc_count Q e o U)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    AbcLatePass Q e o d h Y U a ∨ ¬ AbcLatePass Q e o d h Y U a := by
  let Bad := fun t => ¬ AbcLateStage Q e o d h Y U a t
  have test := fun t (ht : rc_count Q e o t) => abc_late_step_decide w two hh hY hU ha na ht
  have decide : ∀ t, rc_count Q e o t → Bad t ∨ ¬ Bad t :=
    fun t ht => (test t ht).elim (fun yes => .inr (fun no => no yes)) (fun no => .inl no)
  have move : ∀ i j, rc_count Q e o i → rc_count Q e o j → SameRow Q i j → Bad i → Bad j := by
    intro i j _ _ ij bad pass
    exact bad (fun r T m k l W A dr => pass r T m k l W A (rpow_move w dr am_refl ij am_refl))
  rcases abc_quiet_scan w Bad decide move hU with ⟨t,ht,tU,bad⟩|none
  · exact .inr (fun pass => bad (pass t ht tU))
  exact .inl (fun t ht tU => (test t ht).resolve_right (none t ht tU))

#print axioms AbcLatePass
#print axioms abc_late_step_decide
#print axioms abc_late_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
