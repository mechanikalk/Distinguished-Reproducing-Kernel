import AbcFoldWitness
import AbcFoldOrder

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

variable {A B Y Z : X}

/-- Raising the powered endpoints once more by a factor of p−1
    preserves all p-power readings of the gap. -/
theorem abc_fold_keep (w : rw_marked Q e o f M D P)
    (out : AbcPoint Q e o x y z m s)
    (hp : CountPrime Q e o p) (py : CountDvd Q e o p y)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (pk : ¬ CountDvd Q e o p k)
    (xk : rpow_at Q e o x k B) (zk : rpow_at Q e o z k Z)
    (pj : rpow_at Q e o p j A) :
    CountDvd Q e o A y ↔ CongruentCount Q e o A B Z := by
  obtain ⟨hz,nz,_⟩ := abc_positive w out
  obtain ⟨hx,hy,nx,ny,cop,xy,_⟩ := out
  obtain ⟨t,ht,tk⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨v,zt,hv,_⟩ := abc_power w hz nz ht
  obtain ⟨r,_,kv⟩ := cd_mul w hk hv
  obtain ⟨Y,q,hY,_,BY,hq,nq,yq,_⟩ := abc_fold_difference w hx nx hy ny xy ht tk xk zk zt kv
  have hB := abc_power_count w hx xk
  have px : ¬ CountDvd Q e o p x := fun hit => hp.2.2.1 (cop p hp.1 hit py)
  have pq : ¬ CountDvd Q e o p q := by
    intro hit
    obtain ⟨a,_,xq⟩ := cd_mul w hx hq
    obtain ⟨b,_,kB⟩ := cd_mul w hk hB
    have ab := abc_fold_quotient w hx hy ny xy xk zk BY hq yq xq kB hp.1 hp.2.1 py
    have pb := residue_dvd_transport w hp.1 ab (cd_trans w hit ⟨x,hx,aq_comm w xq (cd_axis w hq)⟩)
    exact px (abc_prime_of_power w hp hx xk ((count_euclid w hp hk hB kB pb).resolve_left pk))

  have hA := abc_power_count w hp.1 pj
  have nA := abc_power_live w hp.1 hp.2.1 pj
  have strip := abc_fold_witness_strip w hp hq nq pq hy ny (aq_comm w yq (cd_axis w hq)) pj
  refine strip.trans ⟨?_,residue_gap_dvd w hA hY BY⟩
  rintro ⟨i,hi,Ai⟩
  exact residue_add_multiple w hB hA nA hi Ai BY

#print axioms abc_fold_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
