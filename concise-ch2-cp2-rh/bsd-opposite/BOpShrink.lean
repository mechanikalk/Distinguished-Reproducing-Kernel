import BIvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h i k l m n q t u v x y z : X}

/-- Cancel the old support h from the density bound. The remaining
    comparison l u ≤ t pays for the factor l on the signed reading. -/
theorem bop_shrink (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hH : rc_count Q e o h) (nH : ¬ SameRow Q h o)
    (hl : rc_count Q e o l) (hd : rc_count Q e o d) (hu : rc_count Q e o u)
    (ha : Whole Q e o a) (tH : am_mul Q e o t h n) (lH : am_mul Q e o l h k)
    (ku : am_mul Q e o k u v) (bound : Within Q e o v n)
    (hit : ∀ x y, am_mul Q e o t a x → am_mul Q e o d u y → Box Q e o x y)
    (la : am_mul Q e o l a z) : Box Q e o z d := by
  obtain ⟨s,hs,lu⟩ := cd_mul w hl hu
  have hv := bhc_assoc w (aq_comm w lH (cd_axis w hH)) lu ku
  have st := be_order w hH nH hs ht hv (aq_comm w tH (cd_axis w hH)) bound
  obtain ⟨x,ta,_⟩ := am_total w (cd_axis w ht) a
  obtain ⟨y,hy,du⟩ := cd_mul w hd hu
  obtain ⟨r,lx,_⟩ := am_total w (cd_axis w hl) x
  obtain ⟨j,_,ly⟩ := cd_mul w hl hy
  obtain ⟨c,_,dt⟩ := cd_mul w hd ht
  have jc := be_mono w hd st (packet_commute w lu du ly) dt
  exact be_drop w ht nt hd (whole_mul w (.inl hl) ha la)
    (packet_commute w la ta lx) (aq_comm w dt (cd_axis w ht))
    (be_extent w jc (bq_box_mul w (be_self w hl) (hit x y ta du) lx ly))

/-- The same saved factor k covers the linear bound at every
    cofactor q. The case k = 0 forces the second reading to vanish. -/
theorem bop_spread (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (hd : rc_count Q e o d) (hq : rc_count Q e o q) (ha : Whole Q e o a)
    (mk : am_mul Q e o m k l) (dq : am_mul Q e o d q i)
    (ab : am_mul Q e o a b x) (mx : am_mul Q e o m x y)
    (small : ∀ z, am_mul Q e o l a z → Box Q e o z d)
    (linear : ∀ z, am_mul Q e o k q z → Box Q e o b z) : Box Q e o y i := by
  have hi := count_mul w hd hq dq
  obtain ⟨p,hp,kq⟩ := cd_mul w hk hq
  have box := linear p kq
  rcases hs_row_cases w k o with ko|nk
  · have po := (am_zero w kq).mpr (.inl ko)
    obtain ⟨c,hc,⟨r,hr,cr⟩,sign⟩ := box
    have co := (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl po).mp cr)).1
    have bo : SameRow Q b o := by
      rcases sign with bc|cb
      · exact am_trans bc co
      exact (rc_add_zero w co).mp (an_swap w cb)
    have xo := (am_zero w ab).mpr (.inr bo)
    have yo := (am_zero w mx).mpr (.inr xo)
    exact ⟨o,rc_null am_refl,⟨i,hi,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1⟩,.inl yo⟩
  have hy := whole_mul w (.inl hm) (whole_mul w ha (be_integer w box) ab) mx
  obtain ⟨z,la,_⟩ := am_total w (cd_axis w (count_mul w hm hk mk)) a
  obtain ⟨r,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨s,_,dp⟩ := cd_mul w hd hp
  have lx := am_compose w (aq_comm w mk (cd_axis w hk)) mx ky
  exact be_drop w hk nk hi hy ky (packet_commute w dq kq dp)
    (bq_box_mul w (small z la) box (am_compose w la ab lx) dp)

#print axioms bop_shrink
#print axioms bop_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
