import BSDCubic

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
variable {K L : X → X → X → Prop}


/-- A separate comparison on the smooth curve. Retain the measured
    trace itself as ordinate. Cancellation is valid only off its zeros. -/
theorem bsd_diagonal (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (curve : BSDCubic Q e o K L i p n c)
    (xy : ap_value Q e o x y a) (eu : IntrinsicSum Q e a u)
    (trace : ProbeTrace Q e o K L i a p t) :
    FibrePoint Q e o c u t ↔ BSDHidden Q K L x y ∨ SameRow Q a o ∨ SameRow Q a e := by
  have grp := an_group w
  obtain ⟨q,nq⟩ := grp.reversible.toProbeSum.total n e
  obtain ⟨z,aa,_⟩ := am_total w xy.1 a
  obtain ⟨r,un⟩ := grp.reversible.toProbeSum.total u n
  have qa := defect_assoc w nq eu (an_swap w un)
  have law := fun b => hj_trace (t:=b) w kc lc hi hp pn aa (an_swap w nq)
  have qt := (law t).mp trace
  have rtAxis := an_sum_axis w (an_sum_axis w (an_sum_axis w am_unit am_unit two)
    am_unit nq) (am_closed w aa xy.1) qt
  have hidden := bsd_hidden w kc lc xy aa two nq
  obtain ⟨_,s,b,_,other,rs,_,points,_⟩ := curve.2 x y a u r xy eu un
  have rt := am_move w rs am_refl (grp.single ((law s).mp other) qt) am_refl
  refine (points t).trans ⟨?_,?_⟩
  · intro tt
    rcases hs_row_cases w t o with blank|live
    · exact .inl (hidden.mpr ((ag_rows w am_refl am_refl blank).mp qt))
    have eq := (am_cancel w live (aq_comm w rt rtAxis) tt).mpr am_refl
    have az := grp.cancel qa qt eq
    right
    rcases hs_row_cases w a o with ao|na
    · exact .inl ao
    exact .inr ((am_cancel w na aa (am_one_right w xy.1)).mpr (am_rev az))
  rintro (split|ao|ae)
  · have to' := grp.single qt (hidden.mp split)
    have bo := (am_zero w rt).mpr (.inr to')
    exact am_move w am_zero_left (am_rev to') am_refl (am_rev bo)
  · have zo := (am_zero w aa).mpr (.inl ao)
    have eq := grp.single ((ag_rows w am_refl (am_trans ao (am_rev zo)) am_refl).mp qa) qt
    exact am_move w rt eq am_refl am_refl
  have za := am_congr w aa am_one_left ae am_refl
  have eq := grp.single qa ((ag_rows w am_refl za am_refl).mp qt)
  exact am_move w rt eq am_refl am_refl

/-- Both rational alternatives actually occur at the blank and at the
    unit. Their ordinates come from the same prime and the same tables. -/
theorem bsd_points (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c) :
    ∃ j, IntrinsicSum Q n n j ∧ UnitField Q e o n ∧ UnitField Q e o q ∧ UnitField Q e o j ∧
      ProbeTrace Q e o K L i o p q ∧ FibrePoint Q e o c e q ∧
      ProbeTrace Q e o K L i e p j ∧ FibrePoint Q e o c n j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨j,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  have blank := (hj_trace (d:=o) w kc lc hi hp pn am_zero_left en).mpr (zero q).2
  have unit := (hj_trace (d:=e) w kc lc hi hp pn am_one_left en).mpr
    (defect_assoc w (an_swap w en) two nn)
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  exact ⟨j,nn,(field_rational w).mpr rn,(field_rational w).mpr (zr_add w one rn en),
    (field_rational w).mpr (zr_add w rn rn nn),blank,
    (bsd_diagonal w kc lc hi hp pn two curve (ap_scalar w (am_null w)) (zero e).2 blank).mpr
      (.inr (.inl am_refl)),unit,
    (bsd_diagonal w kc lc hi hp pn two curve (ap_scalar w am_unit) two unit).mpr
      (.inr (.inr am_refl))⟩

#print axioms bsd_diagonal
#print axioms bsd_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
