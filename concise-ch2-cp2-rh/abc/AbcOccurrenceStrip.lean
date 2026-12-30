import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n p i x y z s r : X}

/-- Remove the greatest power of p dividing n. Another occurrence
    in the remaining factor would raise the exponent past its maximum. -/
theorem abc_occurrence_strip (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) :
    ∃ i j x y z, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧
      CountMultiplicity Q e o p n j ∧ rpow_at Q e o p i x ∧ am_mul Q e o p x y ∧
      rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ am_mul Q e o y z n ∧
      (¬ CountDvd Q e o p z) ∧ Smaller Q e o z n := by
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
  have nj := (multiplicity_support w hp tj).mp pn
  obtain ⟨i,hi,ij⟩ := (rc_cases (tally_output w (hit_weight w p) tj)).resolve_left nj
  obtain ⟨⟨y,pj,z,hz,yz⟩,top⟩ := multiplicity_greatest w hp tj
  obtain ⟨x,pi',hx,_⟩ := abc_power w hp.1 hp.2.1 hi
  have px := (rpow_step w pi' ij).mp pj
  have hy := count_mul w hp.1 hx px
  have nz : ¬ SameRow Q z o := fun zo => nn ((am_zero w yz).mpr (.inr zo))
  have ne : ¬ SameRow Q y e := fun ye =>
    hp.2.2.1 (factor_one w hp.1 hx (am_move w px am_refl am_refl ye)).1
  refine ⟨i,j,x,y,z,hi,ij,tj,pi',px,hz,nz,yz,?_,
    cd_drop w hz hy nn (aq_comm w yz (cd_axis w hz)) ne⟩
  rintro ⟨t,ht,pt⟩
  obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨u,_,py⟩ := cd_mul w hp.1 hy
  have ut := am_compose w (aq_comm w py (cd_axis w hy)) pt yz
  exact read_no_back w (show Smaller Q e o j k from ⟨e,count_one w,am_one_live w,jk⟩)
    (top k u (rpow_succ pj jk py) ⟨t,ht,ut⟩)

/-- A positive power contributes exactly one new prime to the radical
    when its prime is absent from the remaining factor. -/
theorem abc_occurrence_radical (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hi : rc_count Q e o i)
    (pi' : rpow_at Q e o p i x) (px : am_mul Q e o p x y)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (yz : am_mul Q e o y z n) (fresh : ¬ CountDvd Q e o p z)
    (zs : AbcRadical Q e o z s) (ps : am_mul Q e o p s r) : AbcRadical Q e o n r := by
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have pj := rpow_succ pi' ij px
  obtain ⟨u,_,hu,_,uniq⟩ := abc_power w hp.1 hp.2.1 hi
  have hx := count_move w hu (uniq x pi')
  have hy := count_mul w hp.1 hx px
  have zn : CountDvd Q e o z n := ⟨y,hy,aq_comm w yz (cd_axis w hz)⟩
  have absent := (((abc_radical_iff w hz nz).mp zs).2.2 p hp).2 fresh
  have miss : ¬ CountDvd Q e o p s := fun div =>
    (multiplicity_support w hp absent).mp div am_refl
  have hr := count_mul w hp.1 zs.1 ps
  refine ⟨hr,?_⟩
  intro t ht
  constructor
  · intro rt q hq nq cover qn
    have prime := (count_image_prime w hq nq).mpr cover
    rcases count_euclid w prime hy hz yz qn with qy|qz
    · have qp := abc_prime_of_power w prime hp.1 pj qy
      exact cd_trans w qp (cd_trans w ⟨s,zs.1,ps⟩ rt)
    have qs := (zs.2 s zs.1).mp (cd_self w zs.1) q hq nq cover qz
    exact cd_trans w qs (cd_trans w ⟨p,hp.1,aq_comm w ps (cd_axis w zs.1)⟩ rt)
  intro all
  have st := (zs.2 t ht).mpr (fun q hq nq cover qz =>
    all q hq nq cover (cd_trans w qz zn))
  have pn : CountDvd Q e o p n := cd_trans w (show CountDvd Q e o p y from ⟨x,hx,px⟩) ⟨z,hz,yz⟩
  have pt := all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn
  exact abc_small_join w hp zs.1 miss st pt ps

#print axioms abc_occurrence_strip
#print axioms abc_occurrence_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
