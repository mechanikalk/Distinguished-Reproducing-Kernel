import RHChartReturn
import RHUnitLift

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The homogeneous image of (1,x) is i times (1,u). Only live factors
    give chart values. The relation is allowed to have several names. -/
def ChartLift (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (x u i : X) :=
  ¬ SameRow Q i o ∧ ∃ U, R (e,x) U ∧ hs_smul Q e o i (e,u) U

def ChartPart (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (x u : X) := ∃ i, ChartLift Q e o R x u i

theorem chart_factor_axis (w : rw_marked Q e o f M D P) (h : ChartLift Q e o R x u i) : Aligned Q e i := by
  obtain ⟨_,_,_,ie,_⟩ := h
  exact ad_axis w ie

theorem lift_first (w : rw_marked Q e o f M D P) (s : hs_smul Q e o i (e,x) U) :
    SameRow Q i U.1 := am_congr w (am_one_right w (ad_axis w s.1)) s.1 am_refl am_refl

theorem lift_image_axis (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (a : Aligned Q e A.1) (au : R A U) : Aligned Q e U.1 := by
  obtain ⟨_,aa⟩ := hs_total w sign a a A.2 A.2
  exact (hs_args w ((law au au _).mp aa)).1

theorem lift_single (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R x v j) :
    SameRow Q i j ∧ SameRow Q u v := by
  obtain ⟨ni,U,h,s⟩ := one
  obtain ⟨_,V,g,t⟩ := two
  have eq := ((hs_preserving_rigid w law all).2.1 _ _ _ _ am_unit am_unit h g).mp ⟨am_refl,am_refl⟩
  have ij := am_trans (lift_first w s) (am_trans eq.1 (am_rev (lift_first w t)))
  exact ⟨ij,(am_cancel w ni s.2 (am_move w t.2 (am_rev ij) am_refl am_refl)).mpr eq.2⟩

theorem lift_iff (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) (h : R (e,x) U) :
    (∃ u, ChartPart Q e o R x u) ↔ ¬ SameRow Q U.1 o := by
  constructor
  · rintro ⟨u,i,ni,V,g,t⟩ z
    have eq := ((hs_preserving_rigid w law all).2.1 _ _ _ _ am_unit am_unit g h).mp ⟨am_refl,am_refl⟩
    exact ni (am_trans (lift_first w t) (am_trans eq.1 z))
  intro live
  have r := lift_image_axis w law am_unit h
  obtain ⟨u,s⟩ := divide_vector w r live U.2
  exact ⟨u,U.1,live,U,h,am_one_right w r,s⟩

theorem lift_chain (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) (other : hs_preserves Q e o sign S) (full : hs_defined Q e S) :
    hs_defined Q e (Chain R S) ∧ hs_preserves Q e o sign (Chain R S) := by
  constructor
  · intro A ra
    obtain ⟨B,h⟩ := all A ra
    obtain ⟨C,g⟩ := full B (lift_image_axis w law ra h)
    exact ⟨C,B,h,g⟩
  rintro _ _ _ _ ⟨_,h,g⟩ ⟨_,l,m⟩ r
  exact (law h l r).trans (other g m r)

/-- Linearity of the second map follows from comparison of all lifts.
    No composition rule for the factors is an input. -/
theorem lift_cocycle (w : rw_marked Q e o f M D P)
    (other : hs_preserves Q e o sign S) (full : hs_defined Q e S)
    (first : ChartLift Q e o R x y i) (second : ChartLift Q e o S y z j)
    (ij : am_mul Q e o i j k) : ChartLift Q e o (Chain R S) x z k := by
  obtain ⟨ni,A,h,s⟩ := first
  obtain ⟨nj,B,g,t⟩ := second
  obtain ⟨C,u⟩ := full A (am_closed w s.1 am_unit)
  have it := (hs_preserving_rigid w other full).2.2.2 _ _ _ _ i i am_unit g u am_refl s
  exact ⟨aq_live w ij ni nj,C,⟨A,h,u⟩,am_compose w ij t.1 it.1,am_compose w ij t.2 it.2⟩

theorem lift_cocycle_iff (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (other : hs_preserves Q e o sign S) (full : hs_defined Q e S)
    (first : ChartLift Q e o R x y i) (second : ChartLift Q e o S y z j) :
    ChartLift Q e o (Chain R S) x z k ↔ am_mul Q e o i j k := by
  refine ⟨?_,lift_cocycle w other full first second⟩
  intro hit
  obtain ⟨a,ij,_⟩ := am_total w (chart_factor_axis w first) j
  obtain ⟨total,keep⟩ := lift_chain w law all other full
  have eq := (lift_single w keep total (lift_cocycle w other full first second ij) hit).1
  exact am_move w ij am_refl am_refl eq

#print axioms ChartLift
#print axioms ChartPart
#print axioms chart_factor_axis
#print axioms lift_first
#print axioms lift_image_axis
#print axioms lift_single
#print axioms lift_iff
#print axioms lift_chain
#print axioms lift_cocycle
#print axioms lift_cocycle_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
