import OPReturnStep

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

/-- At each return step the exponent loses one factor r while the
    known multiple t gains that factor. The modulus stays fixed,
    so the entire prescribed power of r divides the exponent. -/
theorem op_return_order (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (rt : CountDvd Q e o r t) (hu : rc_count Q e o u) (nu : ¬ CountDvd Q e o r u)
    (tu : am_mul Q e o t u y) (ey : IntrinsicSum Q e y x) (ta : am_mul Q e o t b a)
    (wn : rpow_at Q e o x n v) (ve : CongruentCount Q e o a v e) :
    CountDvd Q e o b n := by
  refine rpow_induct pow (fun _ b => ∀ t u y x a n v, rc_count Q e o t →
    (¬ SameRow Q t o) → CountDvd Q e o r t → rc_count Q e o u → (¬ CountDvd Q e o r u) →
    am_mul Q e o t u y → IntrinsicSum Q e y x → am_mul Q e o t b a →
    rpow_at Q e o x n v → CongruentCount Q e o a v e → CountDvd Q e o b n)
    ?_ ?_ t u y x a n v ht nt rt hu nu tu ey ta wn ve
  · intro _ b _ be _ _ _ _ _ n _ _ _ _ _ _ _ _ _ wn _
    exact ⟨n,rpow_count wn,am_move w am_one_left (am_rev be) am_refl am_refl⟩
  intro _ _ b c old ih _ rb t u y x a n v ht nt rt hu nu tu ey ta wn ve
  have hb := (tally_input w ((multiplicity_power w hr old r).1 am_refl)).1
  have hc := count_mul w hr.1 hb rb
  obtain ⟨j,z,t',u',y',hj,rj,xr,tr,hu',nu',prod,step⟩ :=
    op_return_step w two hr odd ht nt rt hu nu tu ey hc ⟨b,hb,rb⟩ ta wn ve
  have zj : rpow_at Q e o z j v := by
    refine rc_induct hj (fun i => ∀ l s, am_mul Q e o r i l → rpow_at Q e o x l s →
      rpow_at Q e o z i s) ?_ ?_ n v rj wn
    · intro i io l s ri xs
      have lo := (am_zero w ri).mpr (.inr io)
      exact rpow_null (rpow_axis w xr) io (rpow_congr w xs (rpow_zero xr.1) am_refl lo)
    intro i m hi prev im l s rm xs
    obtain ⟨q,hq,ri⟩ := cd_mul w hr.1 hi
    obtain ⟨p,_,xp,_⟩ := rpow_total w xr.1 hq
    have qr := ag_distrib w im ri (am_one_right w (cd_axis w hr.1)) rm
    exact rpow_succ (prev q p ri xp) im ((rpow_add_iff w xr xp (an_swap w qr)).mp xs)
  have rt' : CountDvd Q e o r t' := ⟨t,ht,aq_comm w tr (cd_axis w hr.1)⟩
  obtain ⟨s,hs,bs⟩ := ih t' u' y' z a j v (count_mul w ht hr.1 tr) (aq_live w tr nt hr.2.1)
    rt' hu' nu' prod step (am_compose w tr rb ta) zj ve
  exact ⟨s,hs,am_compose w rb bs rj⟩

#print axioms op_return_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
