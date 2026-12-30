import ThermalChannelEnergy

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

/-- Multiplication by the recovered double of the unit. -/
theorem thermal_twice (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (ab : IntrinsicSum Q a a b) : am_mul Q e o r a b := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨z,ra,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) a
  exact am_move w ra am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) two am_one_left am_one_left ra) ab)

/-- Adding the two equalities gives 2E+h = (E+N)+1. -/
theorem thermal_fit_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (sum : IntrinsicSum Q E N b) (be : IntrinsicSum Q b e d)
    (en : IntrinsicSum Q e N t) (eh : IntrinsicSum Q E h t) :
    ∃ p, am_mul Q e o r E p ∧ IntrinsicSum Q h p d := by
  obtain ⟨p,ee⟩ := (an_group w).reversible.toProbeSum.total E E
  exact ⟨p,thermal_twice w two ee,an_swap w
    (thermal_regroup w ee eh (az_rotate w sum (an_swap w en) be))⟩

/-- With h fixed by the measured product, already the first repeat
    distinguishes all normalized coefficients satisfying 1+N=E+h. -/
theorem thermal_fit_calibrated (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (one : ShiftFit Q e o e E N R)
    (en : IntrinsicSum Q e N t) (eh : IntrinsicSum Q E h t) :
    ∀ a b, (ShiftFit Q e o e a b R ∧
      ∃ z, IntrinsicSum Q e b z ∧ IntrinsicSum Q a h z) ↔ SameRow Q a E ∧ SameRow Q b N := by
  intro a b
  constructor
  · rintro ⟨trial,z,eb,ah⟩
    obtain ⟨p,q,u,ep,eq,ap,eq'⟩ := thermal_fit_sum w (am_one_live w) trial one
    have ab := (ag_rows w am_refl (am_congr w ep am_one_left am_refl am_refl) am_refl).mp ap
    have sum := (ag_rows w am_refl (am_congr w eq am_one_left am_refl am_refl) am_refl).mp eq'
    obtain ⟨d,ue⟩ := (an_group w).reversible.toProbeSum.total u e
    obtain ⟨x,ra,hx⟩ := thermal_fit_double w two ab ue eb ah
    obtain ⟨y,re,hy⟩ := thermal_fit_double w two sum ue en eh
    have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
    have ae := (am_cancel w pr.2 ra re).mpr ((an_group w).cancel hx hy am_refl)
    exact ⟨ae,(an_group w).cancel ((ag_rows w ae am_refl am_refl).mp ab) sum am_refl⟩
  rintro ⟨ae,bn⟩
  obtain ⟨p,q,u,np,ep,eq,eu⟩ := one
  exact ⟨⟨p,q,u,am_move w np am_refl (am_rev bn) am_refl,
    (ag_rows w ae am_refl am_refl).mpr ep,eq,eu⟩,
    t,(ag_rows w am_refl bn am_refl).mpr en,(ag_rows w ae am_refl am_refl).mpr eh⟩

/-- Multiply the two unit comparisons to obtain 4 T² N = 9 Z. -/
theorem thermal_fit_scale (w : rw_marked Q e o f M D P)
    (tx : am_mul Q e o T x u) (tw : am_mul Q e o T W v)
    (ru : am_mul Q e o r u A) (sy : am_mul Q e o s Y A)
    (rv : am_mul Q e o r v C) (sb : am_mul Q e o s B C)
    (prod : am_mul Q e o x W N) (yb : am_mul Q e o Y B Z) :
    ∃ j k l m p, am_mul Q e o T T j ∧ am_mul Q e o r r k ∧ am_mul Q e o s s l ∧
      am_mul Q e o j N m ∧ am_mul Q e o k m p ∧ am_mul Q e o l Z p := by
  obtain ⟨j,tt,_⟩ := am_total w (ad_axis w tx) T
  obtain ⟨k,rr,_⟩ := am_total w (ad_axis w ru) r
  obtain ⟨l,ss,_⟩ := am_total w (ad_axis w sy) s
  obtain ⟨m,jn,_⟩ := am_total w (am_closed w tt (ad_axis w tx)) N
  obtain ⟨p,km,_⟩ := am_total w (am_closed w rr (ad_axis w ru)) m
  obtain ⟨q,lz,_⟩ := am_total w (am_closed w ss (ad_axis w sy)) Z
  have ac := aq_quad w rr (aq_quad w tt prod tx tw jn) ru rv km
  have qp := am_congr w (aq_quad w ss yb sy sb lz) ac am_refl am_refl
  exact ⟨j,k,l,m,p,tt,rr,ss,jn,km,am_move w lz am_refl am_refl qp⟩

#print axioms thermal_twice
#print axioms thermal_fit_double
#print axioms thermal_fit_calibrated
#print axioms thermal_fit_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
