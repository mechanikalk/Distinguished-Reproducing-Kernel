import RHCommutator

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
variable {g h f' f'' : X}

/-- From the unit pair, swapping the two middle norms of a four-step
    path changes the first coordinate by d*m + z*m*n, where b+m=c
    and a+n=d. The formula also holds when either gap vanishes. -/
theorem first_column (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z a e e u h) (two : NormStep Q e o z b u h x j)
    (three : NormStep Q e o z c x j y k) (four : NormStep Q e o z d y k p f')
    (rev : NormStep Q e o z c u h v g) (next : NormStep Q e o z b v g t l)
    (last : NormStep Q e o z d t l q f'')
    (delta : IntrinsicSum Q b m c) (dm : am_mul Q e o d m s)
    (zm : am_mul Q e o z m r) (gap : IntrinsicSum Q a n d) (rn : am_mul Q e o r n i) :
    ∃ w', IntrinsicSum Q s i w' ∧ IntrinsicSum Q q w' p := by
  obtain ⟨_,_,ze,eh,ae,au⟩ := one
  have ez := (ag_rows w am_refl (am_congr w ze (am_one_right w (ad_axis w ze))
    am_refl am_refl) am_refl).mp eh
  have ah := (ag_rows w (am_congr w ae (am_one_right w (ad_axis w ae))
    am_refl am_refl) am_refl am_refl).mp au
  obtain ⟨_,_,_,_,bu,_⟩ := id two
  obtain ⟨_,_,_,_,cx,_⟩ := id three
  have rm := az_diff_axis w (ad_axis w bu) (ad_axis w cx) delta
  have rz := ad_axis w zm
  obtain ⟨H,mh,_⟩ := am_total w rm h
  obtain ⟨U,mu,_⟩ := am_total w rm u
  obtain ⟨Z,zmh,_⟩ := am_total w rz H
  obtain ⟨_,zmu,_⟩ := am_total w rz U
  obtain ⟨_,dmh,_⟩ := am_total w (ad_axis w dm) H
  obtain ⟨tr,ka⟩ := order_defect w two three rev next delta mh mu zmu
  obtain ⟨_,uj,_,w',hj,qw⟩ := defect_next w four last tr ka zmh dmh
  -- Since u = a+h, the second-coordinate change cancels r*a.
  obtain ⟨_,ra,_⟩ := am_total w (ad_axis w rn) a
  have sum := ag_distrib w ah ra (am_compose w zm mh zmh) (am_compose w zm mu zmu)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ja := az_difference w uj (zero Z).2 (an_swap w sum)
  -- Expand d*m*h as s + r*d and use r*a + i = r*d.
  obtain ⟨_,zs,_⟩ := am_total w rz s
  have rs := am_closed w dm rm
  have rd := am_compose w zm (aq_comm w dm rm) zs
  have jd := az_rotate w ja (ag_distrib w gap ra rn rd) (zero i).1
  have sd := ag_distrib w ez (am_one_right w rs) (aq_comm w zs rs) (am_compose w dm mh dmh)
  exact ⟨w',az_rotate w sd (an_swap w jd) hj,qw⟩

#print axioms first_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
