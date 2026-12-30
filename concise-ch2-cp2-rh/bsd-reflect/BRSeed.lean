import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d j l n q t x y : X}

/-- At d = 7 the abscissa 3d and ordinate 2d² give a rational point.
    First compare 3³ with 3d+6, then add the unit to obtain 4d.
    Multiplying this equality by d³ gives the point equation. -/
theorem br_seed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (qq : IntrinsicSum Q q q l) (le : IntrinsicSum Q l e d)
    (cube : hs_cube Q e o d c) (qd : am_mul Q e o q d x)
    (dd : am_mul Q e o d d t) (nt : am_mul Q e o n t y) : BJPoint Q e o c x y := by
  have grp := an_group w
  have hq := count_add w (count_one w) prime.1 en
  have hd := rc_succ (count_add w hq hq qq) le
  have aq := cd_axis w hq
  have aj := am_closed w nn (ad_axis w nn)
  have eq := az_rotate w two en ((ri_double w two).mp nn)
  have qn := aq_comm w ((ri_double w two).mpr qq) aq
  obtain ⟨m,sq,_⟩ := am_total w aq q
  obtain ⟨u,qm,_⟩ := am_total w aq m
  obtain ⟨s,qs,_⟩ := am_total w aq l
  obtain ⟨v,jd,_⟩ := am_total w aj d
  have ql := ag_distrib w en (am_one_right w aq) qn sq
  have sq' := ag_distrib w le qs (am_one_right w aq) qd
  have sm := ag_distrib w (an_swap w ql) qs sq qm
  have xl := defect_assoc w sq' ql sm
  have xd := ad_right w grp (an_swap w eq) qd am_one_left jd
  have ue := defect_assoc w xl le xd
  obtain ⟨a,uc,_⟩ := am_total w (am_closed w qm (am_closed w sq aq)) c
  have xa := hs_cube_product w ⟨m,sq,qm⟩ cube qd uc
  obtain ⟨_,dd',dc⟩ := cube
  have dt := am_move w dc am_refl (am_congr w dd' dd am_refl am_refl) am_refl
  obtain ⟨r,tt,_⟩ := am_total w (am_closed w dd (cd_axis w hd)) t
  obtain ⟨b,jr,_⟩ := am_total w aj r
  have vc := am_compose w jd (bhc_assoc w dd dt tt) jr
  have ac := ad_right w grp ue uc am_one_left vc
  have hx := count_mul w hq hd qd
  have hy := count_mul w prime.1 (count_mul w hd hd dd) nt
  exact ⟨zr_whole w (.inl hx),zr_whole w (.inl hy),a,b,xa,aq_quad w nn tt nt nt jr,ac⟩

#print axioms br_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
