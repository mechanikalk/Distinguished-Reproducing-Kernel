import AbcFaceOutside

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d m p x : X}

/-- Multiplication by a prime increases each positive power by
    at least the unit, keeping the exponent below or at that power. -/
theorem abc_prime_power_high (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d)
    (px : rpow_at Q e o p d x) : Within Q e o d x := by
  refine rc_induct hd (fun j => ∀ y, rpow_at Q e o p j y → Within Q e o j y) ?_ ?_ x px
  · intro j jo y py
    exact ⟨y,abc_power_count w hp.1 py,(ag_rows w jo am_refl am_refl).mpr
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩
  intro j k hj prev jk z pz
  obtain ⟨y,py,hy,ny,_⟩ := abc_power w hp.1 hp.2.1 hj
  have yz := (rpow_step w py jk).mp pz
  obtain ⟨g,hg,ng,yg⟩ := cd_drop w hy hp.1 (aq_live w yz hp.2.1 ny)
    (aq_comm w yz (cd_axis w hy)) hp.2.2.1
  obtain ⟨t,ht,te⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨i,hi,ji⟩ := prev y py
  obtain ⟨s,it⟩ := (an_group w).reversible.toProbeSum.total i t
  exact ⟨s,count_add w hi ht it,raq_medial w ji (an_swap w te) jk it yg⟩

/-- A prime dividing m but absent from a must divide the
    cofactor of a in m, so the enlarged product still divides m. -/
theorem abc_small_join (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (fresh : ¬ CountDvd Q e o p a) (am : CountDvd Q e o a m)
    (pm : CountDvd Q e o p m) (pa : am_mul Q e o p a b) : CountDvd Q e o b m := by
  obtain ⟨t,ht,at'⟩ := am
  obtain ⟨u,hu,pu⟩ := (count_euclid w hp ha ht at' pm).resolve_left fresh
  exact ⟨u,hu,am_compose w (aq_comm w pa (cd_axis w ha)) pu at'⟩

#print axioms abc_prime_power_high
#print axioms abc_small_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
