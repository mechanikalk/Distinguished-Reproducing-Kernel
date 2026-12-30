import BPObstruction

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


variable {g h A B C R S U V W Y Z : X}

/-- Read the square class from the horizontal distance on every
    rational point. A zero distance has its own nonsquare trace. -/
theorem bp_filter (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (xr : IntrinsicSum Q x n r) (read : BPTrace Q e o K L i p x t) :
    BPSquare Q e o t ↔ ¬ SameRow Q r o ∧ BPSquare Q e o r := by
  have one := zr_whole w (.inl (count_one w))
  have rr := zr_add w rx (zr_add w one one two) xr
  obtain ⟨_,_,all⟩ := bp_read w kc lc hi hp pn two en rx
  have facts := all t read
  obtain ⟨_,prod,yy⟩ := bp_weight w kc lc hi hp pn en curve rx pt xr read
  rcases hs_row_cases w r o with blank|nr
  · have xn := (ag_rows w am_refl am_refl blank).mp xr
    have eq := bp_anchor_value w kc lc hi hp pn two en nn qj xn read
    refine ⟨?_,fun pair => (pair.1 blank).elim⟩
    rintro ⟨a,ra,aa⟩
    exact (bp_nonsquare w two (an_swap w en) nn qj ra
      (am_move w aa am_refl am_refl (am_rev eq))).elim
  have test := bp_trace_square w rr facts.2.1 ry nr facts.2.2.2 prod yy
  exact ⟨fun sq => ⟨nr,test.mpr sq⟩,fun pair => test.mp pair.2⟩

/-- The trace obstruction rules out the vertical zero and the unit
    abscissa as residual points of any finite rational tangent. -/
theorem bp_exclude (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (y0 : FibrePoint Q e o c W o) :
    ¬ BPFromContact Q e o c W ∧ ¬ BPFromContact Q e o c e := by
  have zero := zr_whole w (.inl (rc_null am_refl))
  constructor
  · intro h
    obtain ⟨rw,_,forced⟩ := bp_obstruction w kc lc hi hp pn two en curve nn qj h
    obtain ⟨t,read,_⟩ := bp_read w kc lc hi hp pn two en rw
    have test := bp_filter w kc lc hi hp pn two en curve nn qj rw zero y0 Wn read
    exact (test.mp (forced t read)).1 am_refl
  intro h
  have eq := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have read : BPTrace Q e o K L i p e q := ⟨o,(eq e).2,
    (hj_trace w kc lc hi hp pn am_zero_left en).mpr (eq q).2⟩
  obtain ⟨a,ra,aa⟩ := (bp_obstruction w kc lc hi hp pn two en curve nn qj h).2.2 q read
  exact bp_three w two (an_swap w en) ra aa

#print axioms bp_filter
#print axioms bp_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
