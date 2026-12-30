import AbcLiftGain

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

variable {A B N R V : X}

/-- At degree three the quotient and the product fill out the same
    sum of two squares. This is the first step of the recurrence. -/
theorem abc_lift_cube (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (data : AbcRaisedData Q e o a b c r h l x y z N s q R u g A B v V) :
    ∃ U V W T, am_mul Q e o a a U ∧ am_mul Q e o b b V ∧ am_mul Q e o a b W ∧
      IntrinsicSum Q U V T ∧ IntrinsicSum Q q W T := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,ab,⟨W,prod,_⟩,_⟩ := point
  obtain ⟨ax,by',out,hq,_,cq,_⟩ := data
  obtain ⟨U,hU,aa⟩ := cd_mul w ha ha
  obtain ⟨S,hS,bb⟩ := cd_mul w hb hb
  obtain ⟨T,US⟩ := (an_group w).reversible.toProbeSum.total U S
  have hW := count_mul w ha hb prod
  have aU := (rpow_step w (rpow_succ (rpow_one w (cd_axis w ha)) two aa) three).mp ax
  have bS := (rpow_step w (rpow_succ (rpow_one w (cd_axis w hb)) two bb) three).mp by'
  obtain ⟨I,_,Wc⟩ := cd_mul w hW hc
  obtain ⟨J,_,cT⟩ := cd_mul w hc (count_add w hU hS US)
  have zI := abc_lift_step w ha hb ab prod ha hb ab aa bb US aU bS out.2.2.2.2.2.1 Wc cT
  obtain ⟨K,qW⟩ := (an_group w).reversible.toProbeSum.total q W
  obtain ⟨L,_,cK⟩ := cd_mul w hc (count_add w hq hW qW)
  have KT := (am_cancel w nc cK cT).mpr ((an_group w).single
    (ag_distrib w qW cq (aq_comm w Wc (cd_axis w hc)) cK) zI)
  exact ⟨U,S,W,T,aa,bb,prod,US,(ag_rows w am_refl am_refl KT).mp qW⟩

#print axioms abc_lift_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
