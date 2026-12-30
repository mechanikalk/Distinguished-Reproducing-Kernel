import OPQuinClassSource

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

/-- A single three in the multiplier forces a second three in
    the square m. Thus the half-length is divisible by three
    whenever the base itself is in the unit class. -/
theorem op_quin_class_general {F U J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hf : rc_count Q e o F) (ft : ¬ CountDvd Q e o t F)
    (tf : am_mul Q e o t F U) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m c v)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (sa : am_mul Q e o U a v) (sb : am_mul Q e o U b z) (mm : IntrinsicSum Q m m z)
    (hJ : rc_count Q e o J) (jl : IntrinsicSum Q J J L) (ke : IntrinsicSum Q k e L) :
    (∃ r, CountPrime Q e o r ∧ CountDvd Q e o r F ∧ CongruentCount Q e o t r e) ∨
      (CongruentCount Q e o t p e ∧ CountDvd Q e o t J) := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 hd (roc_live w one two)
    ⟨e,one,am_one_live w,three⟩
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨i,hi,fb⟩ := cd_mul w hf hb
  have ti := op_reassociate w tf fb sb
  have tm := (count_euclid w ht hd (count_mul w hy hy yy) ((ri_double w two).mpr mm)
    ⟨i,hi,ti⟩).resolve_left td
  have ty : CountDvd Q e o t y := (count_euclid w ht hy hy yy tm).elim (fun h => h) (fun h => h)
  obtain ⟨n,_,tt⟩ := cd_mul w ht.1 ht.1
  have nm := op_pair_dvd w ht.1 hy ty ty tt yy
  have hit := op_unscale w ht.2.1 ht.1 tt ti (cd_add w nm nm mm)
  have tb := (count_euclid w ht hf hb fb hit).resolve_left ft
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨j,hj,pj⟩
    exact hp.2.2.1 (factor_one w hp.1 hj pj).1
  have miss := (op_chain_product w hp pow free (am_one_right w (cd_axis w ha))
    first (readings_unit w).1 first).1
  have pt : ¬ SameRow Q p t := fun eq => miss (cd_move w tb (am_rev eq) am_refl)
  rcases op_quin_class_source w two three hf ft tf hp pt pow base hy yy sa with found|pe
  · exact .inl found
  right
  obtain ⟨x,_,pa⟩ := cd_mul w hp.1 ha
  have tl := ((op_power_hit w hp ht pow first pa ke).2 pe).mp tb
  exact ⟨pe,(count_euclid w ht hd hJ ((ri_double w two).mpr jl) tl).resolve_left td⟩

#print axioms op_quin_class_general
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
