import RHChartUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z N : X × X}
variable {R S : (X × X) → (X × X) → Prop}


/-- Moving the origin changes each raw diagonal value, even at points
    where both charts are defined. -/
theorem chart_moving_loss (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (h : ChartPart Q e o R o x) (nx : ¬ SameRow Q x o) :
    (¬ ∃ a, K o o a ∧ K x x a) ∧ (¬ ∃ b, L o o b ∧ L x x b) := by
  have ne : ¬ ChartPart Q e o R o o := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h
    exact nx (lift_single w law all hi hj).2
  obtain ⟨one,other⟩ := origin_test w k' l' R
  exact ⟨fun ⟨a,p,q⟩ => ne (one.mp ⟨x,a,h,p,q⟩),fun ⟨b,p,q⟩ => ne (other.mp ⟨x,b,h,p,q⟩)⟩

/-- A single point of squared radius one half witnesses the distinction
    between homogeneous isometry and exact table action for both signs. -/
theorem chart_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ x, rball Q e o x ∧ ¬ SameRow Q x o ∧ ∀ sign, ∃ R,
      hs_defined Q e R ∧ hs_preserves Q e o sign R ∧ ChartPart Q e o R o x ∧
      (∃ y U, R (e,y) U ∧ SameRow Q U.1 o ∧ ¬ ∃ v, ChartPart Q e o R y v) ∧
      ¬ TableAction K (ChartPart Q e o R) ∧ ¬ TableAction L (ChartPart Q e o R) := by
  obtain ⟨h,ph,hh,_⟩ := shell_tolerance w (ro_unit w)
  obtain ⟨x,fixed,sq⟩ := ph.1
  have xx := norm_pair_axis w (p:=x) (n:=h) ⟨x,fixed,sq⟩
  have nx : ¬ SameRow Q x o := fun z => ph.2 ((am_zero w sq).mpr (.inl z))
  have bx := (hs_ball w ((shell_equations (p:=o) (m:=h) w xx).2.mpr hh)).mpr ph
  refine ⟨x,bx,nx,?_⟩
  intro sign
  have move : ∃ R, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧ ChartPart Q e o R o x := by
    cases sign with
    | true => exact (signed_orbit w o x).1
    | false => exact ((signed_orbit w o x).2 (rball_origin w)).mp bx
  obtain ⟨R,all,law,hit⟩ := move
  obtain ⟨lossK,lossL⟩ := chart_moving_loss w k' l' law all hit nx
  obtain ⟨a,ka,_⟩ := (ac_total w o o).1
  obtain ⟨b,lb,_⟩ := (ac_total w o o).2
  have ko := (k' _ _ _).mpr ka
  have lo := (l' _ _ _).mpr lb
  exact ⟨R,all,law,hit,moving_pole w law all hit nx,
    fun act => lossK ⟨a,ko,(act.compares hit hit a).mp ko⟩,
    fun act => lossL ⟨b,lo,(act.compares hit hit b).mp lo⟩⟩

#print axioms chart_moving_loss
#print axioms chart_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
