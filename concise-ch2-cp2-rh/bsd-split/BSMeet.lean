import BSIntercept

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Retain the residual factors in the earlier intersection proof so
    that the opposite split vertical can be read on that same line. -/
theorem bs_meet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rm : ZRational Q e o m) (rd : ZRational Q e o d)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (line : BPLineAt Q e o n m d x Y) (pt : FibrePoint Q e o c x Y)
    (second : BPCut Q e o n c m d y)
    (test : ¬ SameRow Q x y ∨ BPContact Q e o m x Y) :
    ∃ z, ZRational Q e o z ∧ BPThird Q e o n c m d x y z ∧
      ∀ a S, am_mul Q e o a a S → IntrinsicSum Q q S o →
      ∃ X' Y' Z l R W, BSFactor Q e a x X' ∧ BSFactor Q e a y Y' ∧ BSFactor Q e a z Z ∧
        am_mul Q e o X' Y' l ∧ am_mul Q e o l Z R ∧ BSIntercept Q e o a q m d W ∧
        BSRow Q e o a W ∧ am_mul Q e o W W R := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_axis w (zr_add w one rn en)
  obtain ⟨u,mm,_⟩ := am_total w (zr_axis w rm) m
  obtain ⟨k,dd,_⟩ := am_total w (zr_axis w rd) d
  obtain ⟨v,md,_⟩ := am_total w (zr_axis w rm) d
  have rv := am_closed w md (zr_axis w rd)
  obtain ⟨j,rj,vv,_⟩ := ah_sum w rv rv
  have ru := am_closed w mm (zr_axis w rm)
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  obtain ⟨b,eb⟩ := grp.reversible.onto e y
  have ra := zr_axis w (zr_sub w rx one ea)
  have rb := zr_axis w (zr_sub w ry one eb)
  obtain ⟨r,_,qa,_⟩ := ah_sum w rq ra
  obtain ⟨s,rs,qb,_⟩ := ah_sum w rq rb
  obtain ⟨A,_,left⟩ := bp_column w rq ru rj ra qa
  obtain ⟨B,_,right⟩ := bp_column w rq ru rj rb qb
  have hit := (bp_cut w kc lc hi hp pn two en curve mm md vv dd ea left).mp ⟨Y,line,pt⟩
  have other := (bp_cut w kc lc hi hp pn two en curve mm md vv dd eb right).mp second
  obtain ⟨h,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨t,ht⟩ := grp.reversible.onto h u
  have prod : am_mul Q e o s t A := by
    rcases (bp_root w left right ab ht rs hit).mp other with eq|st
    · have xy := grp.single ((ag_rows w am_refl eq am_refl).mp ea) eb
      have contact := test.resolve_left (fun ne => ne xy)
      have ah := (ag_rows w am_refl (am_rev eq) am_refl).mp ab
      have prod := (bp_repeat w two en mm md vv ea line left ah ht).mp contact
      exact am_move w prod (grp.single ((ag_rows w am_refl eq am_refl).mp qa) qb) am_refl am_refl
    exact st
  obtain ⟨z,rz,third⟩ := bp_third w kc lc hi hp pn two en curve rm rd rx ry mm md vv dd ea eb
    left qb ab ht hit prod
  obtain ⟨g,eg⟩ := grp.reversible.onto e z
  obtain ⟨t',nz⟩ := grp.reversible.toProbeSum.total n z
  obtain ⟨J,hJ⟩ := grp.reversible.toProbeSum.total h t'
  obtain ⟨l,xy,lz⟩ := bp_total w two ea eb (an_swap w nz) ab hJ
  obtain ⟨_,_,xy',lz',mm'⟩ := third.1
  have Ju := am_trans (grp.single ((ag_rows w (grp.single xy xy') am_refl am_refl).mp lz) lz')
    (am_congr w mm' mm am_refl am_refl)
  have tt := grp.cancel hJ ht Ju
  have qg := defect_assoc w (an_swap w en) eg ((ag_rows w am_refl am_refl tt).mp nz)
  exact ⟨z,rz,third,fun _ _ => bs_intercept w (zr_add w one rn en) rm rd mm md vv dd
    ea eb eg left qb qg ab ht prod hit rb (zr_axis w (zr_sub w rz one eg))⟩

#print axioms bs_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
