import OPReturnTriangle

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

/-- The step at an odd prime removes exactly one prime from the
    new quotient. The correction at length r vanishes modulo r. -/
theorem op_return_prime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hy : rc_count Q e o y) (ry : CountDvd Q e o r y)
    (ey : IntrinsicSum Q e y x) (xr : rpow_at Q e o x r z) :
    ∃ j s a, rc_count Q e o j ∧ (¬ CountDvd Q e o r j) ∧
      am_mul Q e o r j s ∧ am_mul Q e o y s a ∧ IntrinsicSum Q e a z := by
  have hd := rc_succ (count_one w) two
  have rd : ¬ CountDvd Q e o r d := by
    rintro ⟨q,hq,rq⟩
    have qe := (factor_two w hr.1 hq two rq).resolve_left hr.2.2.1
    have dr := am_congr w rq (am_one_right w (cd_axis w hr.1)) am_refl qe
    exact odd (cd_move w (cd_self w hd) am_refl dr)
  obtain ⟨g,h,s,a,b,c,l,hg,yg,rh,ys,ea,gg,br,rr,cl⟩ := op_return_triangle w hr hy ry ey xr
  have rc := residue_dvd_transport w hr.1 (residue_symm cl) ⟨r,hr.1,rr⟩
  have rb := cd_diff w hr.1 (count_add w hg hg gg) (cd_self w hr.1) rc (an_swap w br)
  obtain ⟨i,hi,ri⟩ := (count_euclid w hr hd hg ((ri_double w two).mpr gg) rb).resolve_left rd
  obtain ⟨q,hq,yi⟩ := cd_mul w hy hi
  have rq := op_reassociate w ri (aq_comm w yi (cd_axis w hi)) (aq_comm w yg (cd_axis w hg))
  obtain ⟨j,eq⟩ := (an_group w).reversible.toProbeSum.total e q
  have hj := count_add w (count_one w) hq eq
  obtain ⟨v,_,rj⟩ := cd_mul w hr.1 hj
  have vs := (an_group w).single (ag_distrib w eq (am_one_right w (cd_axis w hr.1)) rq rj) rh
  refine ⟨j,s,a,hj,?_,am_move w rj am_refl am_refl vs,ys,ea⟩
  intro hit
  have div := cd_trans w ry (show CountDvd Q e o y q from ⟨i,hi,yi⟩)
  obtain ⟨k,hk,rk⟩ := cd_diff w hr.1 (count_one w) div hit (an_swap w eq)
  exact hr.2.2.1 (factor_one w hr.1 hk rk).1

/-- If x = 1 + tu returns to one modulo tc, r divides t and c,
    and r misses u, then r divides the exponent. Replace x by its
    r-th power and t by tr without losing the exclusion on u. -/
theorem op_return_step (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (rt : CountDvd Q e o r t)
    (hu : rc_count Q e o u) (nu : ¬ CountDvd Q e o r u)
    (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x)
    (hc : rc_count Q e o c) (rc' : CountDvd Q e o r c) (ta : am_mul Q e o t c a)
    (wn : rpow_at Q e o x n v) (ve : CongruentCount Q e o a v e) :
    ∃ j z t' u' y', rc_count Q e o j ∧ am_mul Q e o r j n ∧ rpow_at Q e o x r z ∧
      am_mul Q e o t r t' ∧ rc_count Q e o u' ∧ (¬ CountDvd Q e o r u') ∧
      am_mul Q e o t' u' y' ∧ IntrinsicSum Q e y' z := by
  have hy := count_mul w ht hu tu
  have ry := cd_trans w rt (show CountDvd Q e o t y from ⟨u,hu,tu⟩)
  obtain ⟨g,h,s,l,_,_,_,hg,yg,nh,ys,el,_⟩ := op_return_triangle w hr hy ry ey wn
  have hh := count_mul w hy hg yg
  have hs := count_add w (rpow_count wn) hh nh
  have al := residue_gap_dvd w (count_mul w ht hc ta) (count_mul w hy hs ys) el (residue_symm ve)
  obtain ⟨b,_,us⟩ := cd_mul w hu hs
  have rb := cd_trans w rc' (op_unscale w nt hc ta (op_reassociate w tu us ys) al)
  have rs := (count_euclid w hr hu hs us rb).resolve_left nu
  have rh := cd_trans w ry (show CountDvd Q e o y h from ⟨g,hg,yg⟩)
  obtain ⟨j,hj,rj⟩ := cd_diff w hr.1 (rpow_count wn) rh rs (an_swap w nh)
  obtain ⟨z,_,xr,_⟩ := rpow_total w (cd_axis w (count_add w (count_one w) hy ey)) hr.1
  obtain ⟨q,i,m,hq,nq,rq,yi,em⟩ := op_return_prime w two hr odd hy ry ey xr
  obtain ⟨t',_,tr⟩ := cd_mul w ht hr.1
  obtain ⟨u',hu',uq⟩ := cd_mul w hu hq
  have nu' := fun hit => nq ((count_euclid w hr hu hq uq hit).resolve_left nu)
  obtain ⟨p,_,ui⟩ := cd_mul w hu (count_mul w hr.1 hq rq)
  obtain ⟨k,_,ur⟩ := cd_mul w hu hr.1
  have ru := op_reassociate w (aq_comm w ur (cd_axis w hr.1)) uq (am_compose w ur rq ui)
  exact ⟨j,z,t',u',m,hj,rj,xr,tr,hu',nu',am_compose w tr ru (op_reassociate w tu ui yi),em⟩

#print axioms op_return_prime
#print axioms op_return_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
