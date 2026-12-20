import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u g v n r x y z m s d q E p j P' : X}

/-- Multiplication by a positive factor outside the prime image
    preserves the exact multiplicity, hence every prime power test. -/
theorem abc_fold_witness_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pd : ¬ CountDvd Q e o p d) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (dE : am_mul Q e o d E q) (pj : rpow_at Q e o p j P') :
    CountDvd Q e o P' E ↔ CountDvd Q e o P' q := by
  obtain ⟨k,Ek⟩ := tally_exists w (hit_weight w p) hE nE
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) k
  have qk := tally_product w (abc_lift_miss w hp hd nd pd) Ek dE zero.1
  exact (multiplicity_power_test w hp Ek pj).trans (multiplicity_power_test w hp qk pj).symm

/-- A prime of E misses both roots and their gap. The two outputs
    agree modulo that prime. Neither the degree nor the old gap
    contributes any copy, so every prime power reads the same in E and y. -/
theorem abc_fold_witness (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (unit : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
      CongruentCount Q e o i E e)
    (cop : CountCoprime Q e o n E) (hp : CountPrime Q e o p) (pE : CountDvd Q e o p E) :
    (¬ CountDvd Q e o p u) ∧ (¬ CountDvd Q e o p v) ∧ CongruentCount Q e o p x z ∧
      (¬ CongruentCount Q e o p u v) ∧
      ∀ j P', rpow_at Q e o p j P' → (CountDvd Q e o P' E ↔ CountDvd Q e o P' y) := by
  obtain ⟨hu,hg,_,ng,_,ug,⟨_,prod,last⟩,_⟩ := base
  obtain ⟨hx,hy,_,ny,_,xy,_⟩ := out
  have old := abc_support_product w hu hg (count_add w hu hg ug) prod last hp
  have pn : ¬ CountDvd Q e o p n := fun hit => hp.2.2.1 (cop p hp.1 hit pE)
  have pg : ¬ CountDvd Q e o p g := fun hit => pn (old.mpr (.inr (.inl hit)))
  have pd : ¬ CountDvd Q e o p d := by
    intro hit
    have Ee := unit p hp.1 hp.2.1 (divisor_within w hp.1 nd hit)
    obtain ⟨k,hk,pk⟩ := residue_dvd_transport w hp.1 Ee pE
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  have hq := count_mul w hd hE dE
  have nq := fun qo => ny ((am_zero w gq).mpr (.inr qo))
  have nE := fun Eo => nq ((am_zero w dE).mpr (.inr Eo))
  have pq : CountDvd Q e o p q := cd_trans w pE ⟨d,hd,aq_comm w dE (cd_axis w hE)⟩
  have py : CountDvd Q e o p y := cd_trans w pq ⟨g,hg,aq_comm w gq (cd_axis w hq)⟩
  refine ⟨fun pu => pn (old.mpr (.inl pu)),fun pv => pn (old.mpr (.inr (.inr pv))),
    (abc_support_gap w hx hy xy hp).mp py,fun uv => pg ((abc_support_gap w hu hg ug hp).mpr uv),?_⟩
  intro j P' pj
  exact (abc_fold_witness_strip w hp hd nd pd hE nE dE pj).trans
    (abc_fold_witness_strip w hp hg ng pg hq nq gq pj)

#print axioms abc_fold_witness_strip
#print axioms abc_fold_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
