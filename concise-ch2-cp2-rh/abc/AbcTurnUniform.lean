import AbcTurnBound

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

variable {I : X}

/-- The multiplier for (4p+3) on the Gaussian squares, multiplied
    by 2^(p+1), works on every original sum at p. The chosen turn
    and both exponents are fixed before either summand is supplied. -/
theorem abc_turn_uniform (w : rw_marked Q e o f M D P)
    (turn : Turn Q e o I) (bound : AbcTurnBound Q e o I) : AbcUniform Q e o := by
  intro p hp _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,pl⟩ := plus p e
  obtain ⟨J,lp⟩ := plus L p
  obtain ⟨U,ju⟩ := plus J e
  obtain ⟨T,uj⟩ := plus U J
  have hL := rc_succ hp pl
  have hJ := count_add w hL hp lp
  have hU := rc_succ hJ ju
  obtain ⟨h,hh,nh,all⟩ := bound T (count_add w hU hJ uj)
    (abc_add_live w hU hJ (roc_live w hJ ju) uj)
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨A,fl,hA,nA,_⟩ := abc_power w hd nd hL
  obtain ⟨B,hB,hA'⟩ := cd_mul w hh hA
  have back : ∀ a b c n r, AbcPoint Q e o a b c n r → (¬ CountDvd Q e o d b) →
      AbcEstimate Q e o c r p B := by
    intro a b c n r point odd
    obtain ⟨i,j,k,m,s,lift⟩ := abc_right_lift w point two odd
    obtain ⟨G,H,x,y,z,g,view,read⟩ := abc_lift_view w turn lift
    exact abc_leg_descent w point two odd lift pl lp ju uj hh nh fl hA'
      (all G H x y z k g s view read)
  refine ⟨B,hB,aq_live w hA' nh nA,?_⟩
  intro a b c n r x y z point read
  rcases abc_one_odd w point two with odd|odd
  · exact back a b c n r point odd x y z read
  exact back b a c n r (abc_point_swap w point) odd x y z read

theorem abc_right_equiv (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcRightBound Q e o := by
  obtain ⟨I,turn⟩ := turn_exists w
  exact ⟨abc_uniform_right,fun bound => abc_turn_uniform w turn (abc_right_turn w turn bound)⟩

theorem abc_turn_equiv (w : rw_marked Q e o f M D P) (turn : Turn Q e o I) :
    AbcUniform Q e o ↔ AbcTurnBound Q e o I :=
  ⟨fun bound => abc_right_turn w turn (abc_uniform_right bound),abc_turn_uniform w turn⟩

#print axioms abc_turn_uniform
#print axioms abc_right_equiv
#print axioms abc_turn_equiv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
