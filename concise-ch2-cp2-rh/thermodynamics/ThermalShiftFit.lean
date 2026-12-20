import ThermalModes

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

/-- A test on a trial pair of coefficients at a relative shift v.
    The actual ratio R will be obtained independently from the
    measured totals. -/
def ShiftFit (Q : X → X → Prop) (e o v E N R : X) : Prop :=
  ∃ p q t, am_mul Q e o v N p ∧ IntrinsicSum Q E p q ∧
    am_mul Q e o v q t ∧ IntrinsicSum Q e t R

theorem thermal_fit_sum (w : rw_marked Q e o f M D P)
    (nv : ¬ SameRow Q v o)
    (first : ShiftFit Q e o v E N R) (next : ShiftFit Q e o v a b R) :
    ∃ p q t, am_mul Q e o v N p ∧ am_mul Q e o v b q ∧
      IntrinsicSum Q E p t ∧ IntrinsicSum Q a q t := by
  obtain ⟨p,t,i,vn,ep,vt,ei⟩ := first
  obtain ⟨q,u,j,vb,aq,vu,ej⟩ := next
  have ut := (am_cancel w nv vu vt).mpr ((an_group w).cancel ej ei am_refl)
  exact ⟨p,q,t,vn,vb,ep,(ag_rows w am_refl am_refl ut).mp aq⟩

/-- The first and second shifts of the original count identify
    both coefficients, also among unsigned or uncalibrated trials. -/
theorem thermal_fit_unique (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (one : ShiftFit Q e o e E N R) (again : ShiftFit Q e o r E N S) :
    ∀ a b, ShiftFit Q e o e a b R ∧ ShiftFit Q e o r a b S ↔
      SameRow Q a E ∧ SameRow Q b N := by
  intro a b
  constructor
  · rintro ⟨first,second⟩
    obtain ⟨p,q,t,eb,en,ap,eq⟩ := thermal_fit_sum w (am_one_live w) first one
    have ab := (ag_rows w am_refl (am_congr w eb am_one_left am_refl am_refl) am_refl).mp ap
    have eN := (ag_rows w am_refl (am_congr w en am_one_left am_refl am_refl) am_refl).mp eq
    have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
    obtain ⟨c,d,u,rb,rn,ac,ed⟩ := thermal_fit_sum w pr.2 second again
    have tb := thermal_regroup w ab (ad_right w (an_group w) two am_one_left am_one_left rb) ac
    have tn := thermal_regroup w eN (ad_right w (an_group w) two am_one_left am_one_left rn) ed
    have bn := (an_group w).cancel tb tn am_refl
    exact ⟨(an_group w).cancel ((ag_rows w bn am_refl am_refl).mp (an_swap w ab))
      (an_swap w eN) am_refl,bn⟩
  rintro ⟨ae,bn⟩
  have move : ∀ {v t}, ShiftFit Q e o v E N t → ShiftFit Q e o v a b t := by
    rintro v t ⟨p,q,z,vn,ep,vq,ez⟩
    exact ⟨p,q,z,am_move w vn am_refl (am_rev bn) am_refl,
      (ag_rows w ae am_refl am_refl).mpr ep,vq,ez⟩
  exact ⟨move one,move again⟩

/-- Multiply the two observed linear factors at an arbitrary
    relative shift. Their sum and product supply the coefficients. -/
theorem thermal_fit_product (w : rw_marked Q e o f M D P)
    {f' : X} (xw : IntrinsicSum Q x W E) (prod : am_mul Q e o x W N)
    (vx : am_mul Q e o v x p) (ep : IntrinsicSum Q e p f')
    (vw : am_mul Q e o v W q) (eq : IntrinsicSum Q e q g)
    (fg : am_mul Q e o f' g R) : ShiftFit Q e o v E N R := by
  obtain ⟨u,vn,_⟩ := am_total w (ad_axis w vx) N
  have pw := am_compose w vx prod vn
  obtain ⟨i,fw,_⟩ := am_total w (ad_axis w fg) W
  have wi := ad_right w (an_group w) ep am_one_left pw fw
  obtain ⟨z,eu⟩ := (an_group w).reversible.toProbeSum.total E u
  have xi := az_rotate w xw wi eu
  obtain ⟨a,vz,_⟩ := am_total w (ad_axis w vx) z
  obtain ⟨b,vi,_⟩ := am_total w (ad_axis w vx) i
  have fq := raq_cross w vw fw vi
  have fb := ag_distrib w eq (am_one_right w (ad_axis w fg)) fq fg
  exact ⟨u,z,a,vn,eu,vz,az_rotate w ep (ag_distrib w xi vx vi vz) fb⟩

#print axioms ShiftFit
#print axioms thermal_fit_sum
#print axioms thermal_fit_unique
#print axioms thermal_fit_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
