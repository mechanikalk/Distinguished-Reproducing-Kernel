import BSDCell
import CountField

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


/-- The convention at the pole preserves unit-field membership too. -/
theorem bsd_reciprocal (w : rw_marked Q e o f M D P) (inv : ac_recip Q e o x y) :
    ZRational Q e o x ↔ ZRational Q e o y := by
  rcases inv with ⟨xo,yo⟩|xy
  · exact ⟨fun _ => zr_whole w (.inl (rc_null yo)),fun _ => zr_whole w (.inl (rc_null xo))⟩
  have live := fun bad => am_one_live w ((am_zero w xy).mpr bad)
  exact ⟨fun rx => count_reciprocal w rx (fun xo => live (.inl xo)) xy,
    fun ry => count_reciprocal w ry (fun yo => live (.inr yo)) (am_reverse w xy)⟩

/-- What is lost on passing from the original pairing to both reported
    labels? Clear only the measured double and triple. The final division
    is possible exactly off the split. This argument uses no prime trial. -/
theorem bsd_descent (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (xk : K x y k) (xl : L x y l) :
    ((UnitField Q e o k ∧ UnitField Q e o l) ↔ UnitField Q e o a ∨ BSDHidden Q K L x y) ∧
    (BSDHidden Q K L x y ↔ UnitField Q e o k ∧ UnitField Q e o l ∧ ¬ UnitField Q e o a) := by
  obtain ⟨b,g,neg,inv,bal⟩ := sight_cubic w kc lc xy xk xl
  obtain ⟨u,v,_,coords⟩ := fibre_extract bal
  obtain ⟨z,t,d,⟨i,j,m,two,three,aa,jt,jz,em,gd,vd⟩,_,ad,_⟩ := fibre_joint w neg coords
  have iff' := bsd_hidden w kc lc xy aa two three
  have root : BSDHidden Q K L x y ↔ SameRow Q t o :=
    ⟨fun hit => (an_group w).single jt (iff'.mp hit),
      fun to' => iff'.mpr ((ag_rows w am_refl am_refl to').mp jt)⟩
  have one := zr_whole w (.inl (count_one w))
  have ci := rc_succ (count_one w) two
  have cj := rc_succ ci three
  have rj := zr_whole w (.inl cj)
  have pos := ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three
  have exclusive : BSDHidden Q K L x y → ¬ UnitField Q e o a := by
    intro hit ra
    have square := rr_norm w (zr_real w ((field_rational w).mp ra)) aa
    exact (ro_rise w square pos (an_swap w jt)).2 (root.mp hit)
  have read : (UnitField Q e o k ∧ UnitField Q e o l) ↔
      UnitField Q e o a ∨ BSDHidden Q K L x y := by
    constructor
    · rintro ⟨rk,rl⟩
      have rg := (bsd_reciprocal w inv).mpr ((field_rational w).mp rl)
      obtain ⟨p,dp⟩ := (an_group w).reversible.toProbeSum.total d d
      have pg := defect_assoc w dp (an_swap w gd) (an_swap w vd)
      have rp := zr_sub w ((field_rational w).mp rk) rg (an_swap w pg)
      have rd := zr_div w ci (ri_two_live w two) rp ((ri_double w two).mpr dp)
      have rm := zr_sub w (zr_add w rg rd gd) one em
      have rt := zr_add w rj (zr_div w cj pos.2 rm jz) jt
      rcases hs_row_cases w t o with to'|nt
      · exact .inr (root.mpr to')
      obtain ⟨s,rs,ts,_⟩ := field_inverse w ((field_rational w).mpr rt) nt
      have sr := (field_rational w).mp rs
      obtain ⟨_,sd,_⟩ := am_total w (zr_axis w sr) d
      have eq := am_assoc w (am_reverse w ts) (aq_comm w ad (zr_axis w rt)) am_one_left sd
      exact .inl ((field_rational w).mpr (zr_mul w sr rd
        (am_move w sd am_refl am_refl (am_rev eq))))
    intro sides
    have facts : ZRational Q e o z ∧ ZRational Q e o d := by
      rcases sides with ra|hit
      · have rat := (field_rational w).mp ra
        have rz := zr_mul w rat rat aa
        exact ⟨rz,zr_mul w rat (zr_add w rj rz jt) ad⟩
      exact ⟨zr_neg w rj (iff'.mp hit),
        zr_whole w (.inl (rc_null ((am_zero w ad).mpr (.inr (root.mp hit)))))⟩
    have rv := zr_add w one (zr_mul w rj facts.1 jz) em
    exact ⟨(field_rational w).mpr (zr_add w rv facts.2 vd),
      (field_rational w).mpr ((bsd_reciprocal w inv).mp (zr_sub w rv facts.2 (an_swap w gd)))⟩
  refine ⟨read,⟨?_,?_⟩⟩
  · intro hit
    have both := read.mpr (.inr hit)
    exact ⟨both.1,both.2,exclusive hit⟩
  rintro ⟨rk,rl,na⟩
  exact (read.mp ⟨rk,rl⟩).resolve_left na

#print axioms bsd_reciprocal
#print axioms bsd_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
