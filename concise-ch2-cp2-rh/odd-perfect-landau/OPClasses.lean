import OPHalf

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

/-- The two ways of building four agree on the same row. -/
theorem op_four (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) : am_mul Q e o d d l := by
  have hd := rc_succ (count_one w) two
  obtain ⟨a,_,dd⟩ := cd_mul w hd hd
  have al := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dd)
    (az_rotate w three two four)
  exact am_move w dd am_refl am_refl al

/-- An odd exponent whose successor has only one factor of two
    must have remainder one on division by four. -/
theorem op_successor_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) (ok : ¬ CountDvd Q e o d k)
    (ke : IntrinsicSum Q k e j) (miss : ¬ CountDvd Q e o l j) :
    CongruentCount Q e o l k e := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have jd := residue_add_right w hd nd (op_odd w two hk ok) (count_one w) ke two
  obtain ⟨u,hu,du⟩ := residue_dvd_transport w hd (residue_symm jd) (cd_self w hd)
  have dd := op_four w two three four
  have ou : ¬ CountDvd Q e o d u := by
    rintro ⟨v,hv,dv⟩
    exact miss ⟨v,hv,am_compose w dd dv du⟩
  have ed : Smaller Q e o e d := ⟨e,count_one w,am_one_live w,two⟩
  obtain ⟨v,a,hv,dv,ae⟩ := (count_class_quotient w hd nd (count_one w) ed).mp
    (op_odd w two hu ou)
  obtain ⟨r,da,_⟩ := am_total w (cd_axis w hd) a
  have lv := am_compose w dd dv da
  have rd := ag_distrib w ae da (am_one_right w (cd_axis w hd)) du
  obtain ⟨s,re⟩ := (an_group w).reversible.toProbeSum.total r e
  have sk := rc_injective w ((rc_add_step w two re).mp rd) ke am_refl
  exact residue_symm (residue_add_multiple w (count_one w) hl nl hv lv
    (an_swap w ((ag_rows w am_refl am_refl sk).mp re)))

/-- The prime and its exponent are separately forced to the unit class.
    The prime's class also gives a point of the unit column with this factor. -/
theorem op_both_classes (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (db : CountDvd Q e o d b) (miss : ¬ CountDvd Q e o l b) :
    CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧ TurnRoot Q e o p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have pe : CongruentCount Q e o l p e :=
    ((count_prime_classes w hp two three four).resolve_right
      (fun pt => miss (op_minus_power w two three four hp pt pow power db))).resolve_left
        (fun pd => op' (cd_move w (cd_self w hd) am_refl (am_rev pd)))
  have hk := tally_output w (hit_weight w p) ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have bj := op_power_residue w hp pow power hl (roc_live w ht four) pe ke
  have ok := (op_power_parity w two hp op' pow power).mp db
  have non : ¬ CountDvd Q e o l j := fun lj =>
    miss (residue_dvd_transport w hl (residue_symm bj) lj)
  exact ⟨pe,op_successor_class w two three four hk ok ke non,
    count_prime_root_classes w hp two three four (.inr pe)⟩

#print axioms op_four
#print axioms op_successor_class
#print axioms op_both_classes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
