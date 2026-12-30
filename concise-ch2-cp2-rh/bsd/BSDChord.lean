import BSDDiagonal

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


/-- Substitute the other measured factor as the ordinate. Even at
    the vertical fixed point the line u+2 meets the same smooth member. -/
theorem bsd_chord (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (curve : BSDCubic Q e o K L i p n c)
    (ru : Aligned Q e u) (un : IntrinsicSum Q u n r) :
    FibrePoint Q e o c u r ↔ SameRow Q r o ∨ SameRow Q u e ∨ SameRow Q u n := by
  have grp := an_group w
  have eo := (grp.reversible.toProbeSum.zero (ra_origin w) e).2
  obtain ⟨a,eu⟩ := grp.reversible.onto e u
  have ra := az_diff_axis w am_unit ru eu
  obtain ⟨z,aa,_⟩ := am_total w ra a
  obtain ⟨q,nq⟩ := grp.reversible.toProbeSum.total n e
  have qa := defect_assoc w nq eu (an_swap w un)
  obtain ⟨_,t,_,_,trace,rt,_,points,_⟩ := curve.2 a e a u r (ap_scalar w ra) eu un
  have qt := (hj_trace w kc lc hi hp pn aa (an_swap w nq)).mp trace
  refine (points r).trans ⟨?_,?_⟩
  · intro rr
    rcases hs_row_cases w r o with ro|nr
    · exact .inl ro
    have az := grp.cancel qa qt ((am_cancel w nr rr rt).mpr am_refl)
    right
    rcases hs_row_cases w a o with ao|na
    · exact .inl (grp.single ((ag_rows w am_refl ao am_refl).mp eu) eo)
    have ae := (am_cancel w na aa (am_one_right w ra)).mpr (am_rev az)
    exact .inr (grp.single ((ag_rows w am_refl ae am_refl).mp eu) two)
  rintro (ro|ue|un')
  · exact am_move w am_zero_left (am_rev ro) am_refl
      (am_rev ((am_zero w rt).mpr (.inl ro)))
  · have ao := grp.cancel eu eo ue
    have za := am_trans ((am_zero w aa).mpr (.inl ao)) (am_rev ao)
    exact am_move w rt am_refl (grp.single ((ag_rows w am_refl za am_refl).mp qt) qa) am_refl
  have ae := grp.cancel eu two un'
  have za := am_congr w aa am_one_left ae am_refl
  exact am_move w rt am_refl (grp.single ((ag_rows w am_refl za am_refl).mp qt) qa) am_refl

/-- Witness the vertical fixed point and both distinct nonzero
    ordinates on the chord. Their x coordinates add to three. -/
def BSDChord (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c : X) : Prop :=
  ∃ u j, IntrinsicSum Q u n o ∧ IntrinsicSum Q n n j ∧
    UnitField Q e o u ∧ UnitField Q e o n ∧ UnitField Q e o q ∧ UnitField Q e o j ∧
    FibrePoint Q e o c u o ∧
    ProbeTrace Q e o K L i o p q ∧ FibrePoint Q e o c e q ∧
    ProbeTrace Q e o K L i e p j ∧ FibrePoint Q e o c n j ∧
    ¬ SameRow Q q o ∧ ¬ SameRow Q j o ∧ ¬ SameRow Q q j ∧
    ∀ x y, Aligned Q e x → IntrinsicSum Q x n y →
      (FibrePoint Q e o c x y ↔ SameRow Q x u ∨ SameRow Q x e ∨ SameRow Q x n)

theorem bsd_chord_points (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c) : BSDChord Q e o K L i p n q c := by
  obtain ⟨j,nn,rn,rq,rj,tq,eq,tj,nj⟩ := bsd_points w kc lc hi hp pn two en curve
  obtain ⟨u,nu⟩ := (an_group w).reversible.onto n o
  have un := an_swap w nu
  have ru := zr_neg w ((field_rational w).mp rn) nu
  have pt := (bsd_chord w kc lc hi hp pn two curve (zr_axis w ru) un).mpr (.inl am_refl)
  have one := zr_whole w (.inl (count_one w))
  have live := (bsd_rational w kc lc hi (zr_whole w (.inl (rc_null am_refl))) tq).2
  have diff : ¬ SameRow Q q j := by
    intro qj
    have ne := (an_group w).cancel (an_swap w nn) (an_swap w en) (am_rev qj)
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ne)
  refine ⟨u,j,un,nn,(field_rational w).mpr ru,rn,rq,rj,pt,tq,eq,tj,nj,
    live,(bsd_rational w kc lc hi one tj).2,diff,?_⟩
  intro x y rx xn
  refine (bsd_chord w kc lc hi hp pn two curve rx xn).trans ⟨?_,?_⟩
  · exact fun cases' => cases'.imp (fun yo =>
      (an_group w).cancel (an_swap w xn) nu yo) (fun v => v)
  exact fun cases' => cases'.imp (fun xu =>
    (an_group w).single ((ag_rows w xu am_refl am_refl).mp xn) un) (fun v => v)

#print axioms bsd_chord
#print axioms BSDChord
#print axioms bsd_chord_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
