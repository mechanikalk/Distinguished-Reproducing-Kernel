import OPClassSevenHalf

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


/-- The shared prime in x²−x+1 must be seven. This forces the
    opposite of both alternatives from the full power of three. -/
theorem op_class_seven_contradiction {F S I U V J L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (seven : IntrinsicSum Q t l S)
    (ts : am_mul Q e o t S I) (iu : am_mul Q e o I U V)
    (hu : rc_count Q e o U) (tu : ¬ CountDvd Q e o t U)
    (avoid : ∀ r, CountPrime Q e o r → CountDvd Q e o r U → ¬ CongruentCount Q e o t r e)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (free : ¬ CountDvd Q e o p m)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (base : DivisorRead Q e o m c v) (om : ¬ CountDvd Q e o d m)
    (ov : ¬ CountDvd Q e o d v)
    (sa : am_mul Q e o V a v) (sb : am_mul Q e o V b z) (mm : IntrinsicSum Q m m z)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (jj : IntrinsicSum Q J J L) (ke : IntrinsicSum Q k e L) : False := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hs := op_seven_prime w two three four seven
  have hi := count_mul w ht.1 hs.1 ts
  have hv := count_mul w hi hu iu
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ov
  obtain ⟨pe,tj⟩ := op_class_seven_half w two three four five seven ts iu hu tu avoid hp pow
    first base hy yy sa sb mm hJ jj ke
  obtain ⟨q,hq,qv,qt,qe,r,x,g,C,tr,px,xx,qc,same⟩ :=
    op_quin_force w two three hp odd pe pow first ke hJ nJ jj tj base om ov hv sb mm
  have qi := (count_euclid w hq hi hu iu qv).resolve_right fun qu => avoid q hq qu qe
  have qs := (count_euclid w hq ht.1 hs.1 ts qi).resolve_left
    (op_distinct_free w ht hq (fun eq => qt (am_rev eq)))
  have sq := (hs_row_cases w S q).resolve_right fun ne => op_distinct_free w hs hq ne qs
  have si : CountDvd Q e o S I := ⟨t,ht.1,aq_comm w ts (cd_axis w hs.1)⟩
  have sz := cd_trans w (cd_trans w si ⟨U,hu,iu⟩) ⟨b,(count_read_counts w first.2).2.2,sb⟩
  have sd := fixed_small_nonmultiple w hs.1 hs.2.1 hd (roc_live w (count_one w) two)
    (op_limit_strict w hd hs.1 ⟨e,count_one w,three⟩
      ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,seven⟩)
  have sm := (count_euclid w hs hd (count_mul w hy hy yy) ((ri_double w two).mpr mm) sz).resolve_left sd
  have sp := op_distinct_free w hp hs (fun eq => free (cd_move w sm (am_rev eq) am_refl))
  obtain ⟨d',hd',qd⟩ := qc
  obtain ⟨nt,miss⟩ := op_class_seven_miss w two three four seven hp sp px xx
    (count_mul w hq.1 hd' qd) same (cd_move w ⟨d',hd',qd⟩ (am_rev sq) am_refl)
  obtain ⟨u,pu⟩ := (an_group w).reversible.toProbeSum.total p e
  exact (op_class_seven_length w two three four seven ts iu hu tu avoid hp pe pow first base
    hy yy sa sb mm ke hJ jj tr pu).elim nt (miss u pu)

#print axioms op_class_seven_contradiction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
