import OPDoubleBandKeep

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

/-- A product test indexed by the lower endpoint only. The right
    side mentions neither an individual candidate nor a primality test. -/
theorem op_double_band_unbounded (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g) :
    (∀ j, rc_count Q e o j → ∃ x c s, rc_count Q e o x ∧ Smaller Q e o j x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o s) ↔
    (∀ j, rc_count Q e o j → ∃ n, rc_count Q e o n ∧ Within Q e o d n ∧
      Smaller Q e o j n ∧ ∀ y, OPDoubleBand Q e o d n y → ¬ SameRow Q y e) := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  constructor
  · intro many j hj
    obtain ⟨r,jd⟩ := (an_group w).reversible.toProbeSum.total j d
    have hr := count_add w hj hd jd
    obtain ⟨b,hb,dr⟩ := cd_mul w hd hr
    obtain ⟨x,c,s,hx,bx,xx,ce,hs⟩ := many b hb
    have eb : Within Q e o e b := by
      have er := within_trans w (show Within Q e o e d from ⟨e,count_one w,two⟩)
        ⟨j,hj,an_swap w jd⟩
      exact within_trans w er ⟨r,hr,(ri_double w two).mp dr⟩
    have even := (cd_decide w hd hx).resolve_right (fun ox => read_no_back w bx
      (within_trans w (show Within Q e o x e from ⟨o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr ((op_square_odd w two hx ox xx ce).2.mp hs)⟩) eb))
    obtain ⟨n,hn,dn⟩ := id even
    have rn := (op_bound w hn hr).resolve_left (fun nr =>
      read_no_back w bx (op_within_mul w hd nr dn dr))
    obtain ⟨k,hk,_,rk⟩ := id rn
    have low := within_trans w (show Within Q e o d r from ⟨j,hj,an_swap w jd⟩) ⟨k,hk,rk⟩
    have jn := (op_bound w hn hj).resolve_left (fun nj =>
      read_no_back w rn (within_trans w nj ⟨d,hd,jd⟩))
    have nx : Smaller Q e o n x := ⟨n,hn,fun no => nd (by
      obtain ⟨a,ha,da⟩ := low
      exact (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w ha)
        ((ag_rows w am_refl am_refl no).mp da)).1),(ri_double w two).mp dn⟩
    exact ⟨n,hn,low,jn,fun _ test =>
      (op_double_band_keep w two hn low dn test hx even nx
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ xx ce hs).2⟩
  intro many j hj
  obtain ⟨n,hn,low,jn,all⟩ := many j hj
  obtain ⟨z,_,dz⟩ := cd_mul w hd hn
  obtain ⟨y,test⟩ := op_double_band_exists w two hn
  obtain ⟨x,c,s,hx,_,ix,_,xx,ce,hs,_⟩ :=
    op_double_band_hit w two three four five hn low dz test (all y test)
  obtain ⟨k,hk,_,jk⟩ := jn
  have jx := (op_bound w hx hj).resolve_left (fun xj =>
    read_no_back w ix (within_trans w xj ⟨k,hk,jk⟩))
  exact ⟨x,c,s,hx,jx,xx,ce,hs⟩

#print axioms op_double_band_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
