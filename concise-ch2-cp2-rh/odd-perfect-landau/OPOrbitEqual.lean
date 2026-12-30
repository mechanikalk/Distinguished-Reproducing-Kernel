import OPOrbitOffset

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

/-- Agreement at each of the three indices turns the two modular
    averages into an exact average of the offsets. -/
theorem op_offset_average (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n) (four : IntrinsicSum Q n e l)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (ht : rc_count Q e o t) (hu : rc_count Q e o u)
    (same : ∀ i x y, rc_count Q e o i → OPOrbitRow Q e o r z t i x →
      OPOrbitRow Q e o r z u i y → ∃ d, OPQuarter Q e o l z x d ∧ OPQuarter Q e o l z y d)
    (hi : rc_count Q e o i) (ie : IntrinsicSum Q i e j) (ig : IntrinsicSum Q i g k)
    (first : OPOrbitOffset Q e o r z t u i x) (second : OPOrbitOffset Q e o r z t u j y)
    (last : OPOrbitOffset Q e o r z t u k v) :
    ∃ h, IntrinsicSum Q x x h ∧ IntrinsicSum Q y v h := by
  obtain ⟨_,a,a',ta,ua,ax⟩ := first
  obtain ⟨_,p,p',tp,up,py⟩ := second
  obtain ⟨_,q,q',tq,uq,qv⟩ := last
  obtain ⟨d,ad,ad'⟩ := same i a a' hi ta ua
  obtain ⟨f',pf,pf'⟩ := same j p p' (rc_succ hi ie) tp up
  obtain ⟨s,qs,qs'⟩ := same k q q' (count_add w hi (rpow_count rg) ig) tq uq
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,aa⟩ := plus a a
  obtain ⟨h',aa'⟩ := plus a' a'
  obtain ⟨d',pq⟩ := plus p q
  obtain ⟨s',pq'⟩ := plus p' q'
  have left := op_orbit_average w two hz rb cm hr rg ie ig ht ta tp tq aa pq
  have right := op_orbit_average w two hz rb cm hr rg ie ig hu ua up uq aa' pq'
  obtain ⟨_,eq,eq'⟩ := op_quarter_lift w two three four hz ad ad' ad ad' pf pf' qs qs'
    aa pq aa' pq' left right
  exact op_balance_grid_lift w ax py qv aa aa' pq pq' eq eq'

/-- A maximum over a period propagates to the successor.
    In particular the first two offsets must agree. -/
theorem op_orbit_equal (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n) (four : IntrinsicSum Q n e l)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (ht : rc_count Q e o t) (hu : rc_count Q e o u)
    (same : ∀ i x y, rc_count Q e o i → OPOrbitRow Q e o r z t i x →
      OPOrbitRow Q e o r z u i y → ∃ d, OPQuarter Q e o l z x d ∧ OPQuarter Q e o l z y d)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e)
    (first : OPOrbitOffset Q e o r z t u o x) (second : OPOrbitOffset Q e o r z t u e y) :
    SameRow Q x y := by
  obtain ⟨h,zz⟩ := (an_group w).reversible.toProbeSum.total z z
  refine op_peak_constant w (OPOrbitOffset Q e o r z t u) (count_add w hz.1 hz.1 zz)
    (fun _ => op_offset_exists w hr hz ht hu) (fun _ _ _ => op_offset_bound w zz)
    (fun _ _ _ _ _ _ ij => op_offset_single w hz ij)
    (rpow_count ra) na ?_ (rpow_count rg)
    (fun _ _ _ _ _ _ => op_offset_average w two three four hr hz rg rb cm ht hu same)
    first second
  rintro i j v _ ij ⟨hv,d,s,td,us,off⟩
  exact ⟨hv,d,s,op_orbit_period w hr hz ra pe ht ij td,op_orbit_period w hr hz ra pe hu ij us,off⟩

#print axioms op_offset_average
#print axioms op_orbit_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
