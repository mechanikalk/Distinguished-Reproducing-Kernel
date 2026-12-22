import OPSpanRemainder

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

/-- One prime power supplies the multiplier. Every other factor
    left after removing S² divides J². -/
theorem op_span_donor {S J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (ss : am_mul Q e o S S r) (hJ : rc_count Q e o J)
    (jj : IntrinsicSum Q J J L) (sq : am_mul Q e o J J t)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e L)
    (sb : am_mul Q e o S b z) (hit : CountDvd Q e o S b)
    (mm : IntrinsicSum Q m m z) (base : DivisorRead Q e o m c u)
    (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (sm : CountDvd Q e o S m) (sa : am_mul Q e o S a u) (rx : am_mul Q e o r x m) :
    ∃ q i g v, CountPrime Q e o q ∧ (¬ CountDvd Q e o q d) ∧ rpow_at Q e o q i g ∧
      rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ am_mul Q e o g v x ∧ CountDvd Q e o v t := by
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  obtain ⟨q,i,g,C,I,Z,c',V,Y,H,hq,qi,gc,scan,rest,_,va,sc,hY,YY,qq,hg'⟩ :=
    op_sept_split w two hS hp pow base om ou sa sm hy yy
  have hc := (count_read_counts w rest.2).1
  have hg := (count_read_counts w scan.2).1
  have cm : CountDvd Q e o C m := ⟨g,hg,aq_comm w gc (cd_axis w hc)⟩
  have oc : ¬ CountDvd Q e o d C := fun dc => om (cd_trans w dc cm)
  obtain ⟨v,hv,nv,rv,vt⟩ := op_span_remainder w two hS ss hJ jj sq hp pow first ke sb hit
    rest (cd_add w cm cm mm) va oc sc hY YY
  obtain ⟨j,_,vg⟩ := cd_mul w hv hg
  have rj := op_reassociate w rv vg (aq_comm w gc (cd_axis w hc))
  have jx := (am_cancel w (aq_live w ss hS.2.1 hS.2.1) rj rx).mpr am_refl
  refine ⟨q,i,g,v,hq,?_,qi,hv,nv,am_move w (aq_comm w vg (cd_axis w hg)) am_refl am_refl jx,vt⟩
  rintro ⟨w',hw,qw⟩
  have we := (factor_two w hq.1 hw two qw).resolve_left hq.2.2.1
  have dq := am_congr w qw (am_one_right w (cd_axis w hq.1)) am_refl we
  have gm : CountDvd Q e o g m := ⟨C,hc,gc⟩
  have qh := divisor_within w hq.1 (aq_live w qq hq.2.1 hq.2.1) ⟨q,hq.1,qq⟩
  have ni : ¬ SameRow Q i o := by
    intro io
    have ge := rpow_congr w qi (rpow_zero (cd_axis w hq.1)) am_refl io
    obtain ⟨j,hj,qj⟩ := within_trans w qh hg'
    exact hq.2.2.1 ((count_partition w hq.1 hj ((ag_rows w am_refl am_refl ge).mp qj)).resolve_left
      (fun part => hq.2.1 part.1)).1
  have qg := (multiplicity_support w hq ((multiplicity_power w hq qi q).1 am_refl)).mpr ni
  exact om (cd_move w (cd_trans w qg gm) (am_rev dq) am_refl)

#print axioms op_span_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
