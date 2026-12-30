import OPClassSevenLength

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


/-- With 21U as multiplier, the class of p forces the half-length
    to contain three. The factor seven is allowed in the multiplier,
    but every prime of U must miss the unit class modulo three. -/
theorem op_class_seven_half {F S I U V J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (ts : am_mul Q e o t S I) (iu : am_mul Q e o I U V)
    (hu : rc_count Q e o U) (tu : ¬ CountDvd Q e o t U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m c v)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (sa : am_mul Q e o V a v) (sb : am_mul Q e o V b z) (mm : IntrinsicSum Q m m z)
    (hJ : rc_count Q e o J) (jl : IntrinsicSum Q J J L) (ke : IntrinsicSum Q k e L) :
    CongruentCount Q e o t p e ∧ CountDvd Q e o t J := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  obtain ⟨f',hf,su⟩ := cd_mul w hs.1 hu
  have tf := op_reassociate w ts su iu
  have st : ¬ SameRow Q S t := fun eq => read_no_back w
    (show Smaller Q e o t S from ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,seven⟩)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  have ft : ¬ CountDvd Q e o t f' := fun hit =>
    (count_euclid w ht hs.1 hu su hit).elim (op_distinct_free w hs ht st) tu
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
  have pe := op_class_seven_source w two three four five seven ts iu hu tu avoid hp pt pow base hy yy sa
  obtain ⟨x,_,pa⟩ := cd_mul w hp.1 ha
  have tl := ((op_power_hit w hp ht pow first pa ke).2 pe).mp tb
  exact ⟨pe,(count_euclid w ht hd hJ ((ri_double w two).mpr jl) tl).resolve_left td⟩

#print axioms op_class_seven_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
