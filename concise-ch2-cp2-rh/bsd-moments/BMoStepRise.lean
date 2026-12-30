import BMoPow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k l a d r c s x t u v p q y : X}

/-- For t = s + x, the increase in the kth power is at most k x t^(k−1).
    The next increase is t times the preceding increase plus x times the
    preceding power of s. -/
theorem bmo_step_rise (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k)
    (hs : rc_count Q e o s) (hx : rc_count Q e o x) (sx : IntrinsicSum Q s x t)
    (su : rpow_at Q e o s k u) (tv : rpow_at Q e o t k v)
    (ty : rpow_at Q e o t l y) (xy : am_mul Q e o x y p) (kp : am_mul Q e o k p q) :
    ∃ g, IntrinsicSum Q u g v ∧ Within Q e o g q := by
  have ht := count_add w hs hx sx
  have grp := an_group w
  refine rc_induct hl (fun a => ∀ k u v y p q, IntrinsicSum Q a e k →
    rpow_at Q e o s k u → rpow_at Q e o t k v → rpow_at Q e o t a y →
    am_mul Q e o x y p → am_mul Q e o k p q →
    ∃ g, IntrinsicSum Q u g v ∧ Within Q e o g q) ?_ ?_ k u v y p q lk su tv ty xy kp
  · intro a ao k u v y p q ak su tv ty xy kp
    have ke := am_rev ((rc_add_zero w ao).mp (an_swap w ak))
    have us := rpow_congr w su (rpow_one w (cd_axis w hs)) am_refl ke
    have vt := rpow_congr w tv (rpow_one w (cd_axis w ht)) am_refl ke
    have ye := (rpow_zero_iff w (cd_axis w ht) ao).mp ty
    have px := am_congr w xy (am_one_right w (cd_axis w hx)) am_refl ye
    have qx := am_congr w kp am_one_left ke px
    exact ⟨x,(ag_rows w us am_refl vt).mpr sx,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev qx)⟩
  intro a b ha ih ab k u v y p q bk su tv ty xy kp
  have hb := rc_succ ha ab
  obtain ⟨m,sm,hm⟩ := bmo_pow w hs hb
  obtain ⟨n,tn,hn⟩ := bmo_pow w ht ha
  obtain ⟨i,hi,xn⟩ := cd_mul w hx hn
  obtain ⟨j,hj,bi⟩ := cd_mul w hb hi
  obtain ⟨g,mg,gj⟩ := ih b m y n i j ab sm ty tn xn bi
  obtain ⟨l,_,xm⟩ := cd_mul w hx hm
  obtain ⟨r,_,tm⟩ := cd_mul w ht hm
  obtain ⟨h,tg,_⟩ := am_total w (cd_axis w ht) g
  obtain ⟨z,_,tj⟩ := cd_mul w ht hj
  obtain ⟨d,lh⟩ := grp.reversible.toProbeSum.total l h
  have ul := ad_right w grp sx ((rpow_step w sm bk).mp su) xm tm
  have rh := ag_distrib w mg tm tg ((rpow_step w ty bk).mp tv)
  have ti := packet_commute w xn ((rpow_step w tn ab).mp ty) xy
  have bp := packet_commute w ti bi tj
  have lp := be_mono w hx (bmo_mono w hs ht ⟨x,hx,sx⟩ sm ty) xm xy
  exact ⟨d,az_rotate w ul lh rh,bds_harmonic_add w lp (be_mono w ht gj tg tj)
    lh (an_swap w (ad_right w grp bk bp am_one_left kp))⟩

/-- At the first hit the previous sum must be zero. Otherwise the
    preceding index is positive and can be cancelled. -/
theorem bmo_step_cut (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hr : rc_count Q e o r) (rd : Within Q e o r d)
    (hs : rc_count Q e o s) (hx : rc_count Q e o x) (sx : IntrinsicSum Q s x t)
    (su : rpow_at Q e o s k u) (rc : am_mul Q e o r c v) (old : Within Q e o u v)
    (kx : am_mul Q e o k x p) (ap : am_mul Q e o a p q) :
    Within Q e o t q ∨ (¬ SameRow Q d o ∧ Within Q e o q t) := by
  have hp := count_mul w hk hx kx
  rcases hs_row_cases w d o with eq|nd
  · obtain ⟨i,hi,ri⟩ := rd
    have ro := (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl eq).mp ri)).1
    have vo := (am_zero w rc).mpr (.inl ro)
    obtain ⟨j,hj,uj⟩ := old
    have uo := (ro_proper w (roc_nonnegative w (bmo_count w hs su)) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl vo).mp uj)).1
    have so := (hs_row_cases w s o).resolve_right (fun ns => bmo_live w ns su uo)
    have tx := am_rev ((rc_add_zero w so).mp (an_swap w sx))
    have tp := be_mono w hx (be_pos w hk nk)
      (am_move w (am_one_right w (cd_axis w hx)) am_refl am_refl (am_rev tx))
      (aq_comm w kx (cd_axis w hx))
    exact .inl (within_trans w tp (be_mono w hp (be_pos w ha na)
      (am_one_right w (cd_axis w hp)) (aq_comm w ap (cd_axis w hp))))
  obtain ⟨i,hi,ti|qi⟩ := rc_distance w (count_add w hs hx sx) (count_mul w ha hp ap)
  · exact .inl ⟨i,hi,ti⟩
  exact .inr ⟨nd,i,hi,qi⟩

#print axioms bmo_step_rise
#print axioms bmo_step_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
