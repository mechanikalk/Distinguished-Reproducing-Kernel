import OPSilent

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

/-- An odd count either has the unit remainder modulo four or
    has a prime divisor absent from every return on the column. -/
theorem op_silent_class (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hx : rc_count Q e o x) (ox : ¬ CountDvd Q e o d x) :
    CongruentCount Q e o l x e ∨ ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧
      ¬ TurnRoot Q e o p := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have nx : ¬ SameRow Q x o := fun xo => ox (cd_zero w hd xo)
  refine count_prime_induction w hx nx (fun a => CountDvd Q e o a x →
    CongruentCount Q e o l a e ∨ ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧
      ¬ TurnRoot Q e o p) ?_ ?_ (cd_self w hx)
  · intro a ae _
    exact .inl (residue_of_row w hl nl (count_move w (count_one w) (am_rev ae)) ae)
  intro p a b hp ha _ ih pa bx
  have px := cd_trans w (show CountDvd Q e o p b from ⟨a,ha,pa⟩) bx
  have ax := cd_trans w (show CountDvd Q e o a b from ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩) bx
  rcases ih ax with ae|hit
  · obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
    rcases cd_decide w hl hm with ⟨k,hk,lk⟩|miss
    · have pe := residue_symm (residue_add_multiple w (count_one w) hl nl hk lk (an_swap w me))
      exact .inl (residue_mul w hl nl pe ae pa am_one_left)
    refine .inr ⟨p,hp,px,?_⟩
    intro root
    have pe := op_odd_divisor_class w two three four hp.1 (fun dp => ox (cd_trans w dp px)) root
    exact miss (residue_gap_dvd w hl hm (an_swap w me) (residue_symm pe))
  exact .inr hit

/-- Crossing twice an odd count separates the two odd remainders.
    At least one endpoint has a prime absent from the column. -/
theorem op_silent_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ox : ¬ CountDvd Q e o d x) (oy : ¬ CountDvd Q e o d y)
    (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (dq : am_mul Q e o d q z) (xy : IntrinsicSum Q x z y) :
    ∃ p, CountPrime Q e o p ∧ (CountDvd Q e o p x ∨ CountDvd Q e o p y) ∧
      ¬ TurnRoot Q e o p := by
  rcases op_silent_class w two three four hx ox with xe|⟨p,hp,px,miss⟩
  · rcases op_silent_class w two three four hy oy with ye|⟨p,hp,py,miss⟩
    · have hd := rc_succ (count_one w) two
      have hl := rc_succ (rc_succ hd three) four
      have con := residue_trans w hl xe (residue_symm ye)
      have lz := residue_gap_dvd w hl (count_mul w hd hq dq) xy con
      exact (oq (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dq lz)).elim
    exact ⟨p,hp,.inr py,miss⟩
  exact ⟨p,hp,.inl px,miss⟩

#print axioms op_silent_class
#print axioms op_silent_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
