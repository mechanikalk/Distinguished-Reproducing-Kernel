import OPFiveIdentity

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

/-- Follow the prime factors of a consecutive product's predecessor.
    Until a factor of class four appears, the product stays in class one. -/
theorem op_five_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e y) (xy : am_mul Q e o x y z)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e z) (sl : CongruentCount Q e o q s l) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p s ∧ CongruentCount Q e o q p l := by
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have free : ¬ CountDvd Q e o q s := fun qs =>
    fixed_small_nonmultiple w hq.1 hq.2.1 (rc_succ ht four) (roc_live w ht four)
      ⟨e,count_one w,am_one_live w,five⟩ (residue_dvd_transport w hq.1 sl qs)
  have ns : ¬ SameRow Q s o := fun so => free (cd_zero w hq.1 so)
  have scan := count_prime_induction w hs ns (fun a => CountDvd Q e o a s →
    CongruentCount Q e o q a e ∨
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p s ∧ CongruentCount Q e o q p l)
    (fun _ ae _ => .inl (residue_of_row w hq.1 hq.2.1 (count_move w (count_one w) (am_rev ae)) ae))
    (by
      intro p a b hp ha _ ih pa bs
      have ps := cd_trans w (show CountDvd Q e o p b from ⟨a,ha,pa⟩) bs
      have miss : ¬ CountDvd Q e o q p := fun qp => free (cd_trans w qp ps)
      rcases op_five_class w two three four five hp.1 hp.2.1 miss hx xe xy hs se ps with pe|pl
      · rcases ih (cd_trans w ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩ bs) with ae|found
        · exact .inl (residue_mul w hq.1 hq.2.1 pe ae pa am_one_left)
        exact .inr found
      exact .inr ⟨p,hp,ps,pl⟩)
  apply (scan (cd_self w hs)).resolve_left
  intro unit
  have el := residue_trans w hq.1 (residue_symm unit) sl
  exact fixed_small_nonmultiple w hq.1 hq.2.1 ht (roc_live w hd three)
    ⟨d,hd,roc_live w (count_one w) two,az_rotate w four two five⟩
    (residue_gap_dvd w hq.1 ht (an_swap w four) el)

#print axioms op_five_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
