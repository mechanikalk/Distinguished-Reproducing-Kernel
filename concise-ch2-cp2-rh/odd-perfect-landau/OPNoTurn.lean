import OPOddTest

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

/-- Each prime in an odd divisor of a square plus one is in the
    unit class modulo four. Multiplication preserves that class. -/
theorem op_odd_divisor_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (odd : ¬ CountDvd Q e o d b) (root : TurnRoot Q e o b) :
    CongruentCount Q e o l b e := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have nb : ¬ SameRow Q b o := fun bo => odd (cd_zero w hd bo)
  obtain ⟨x,a,s,hx,xx,ae,bs⟩ := root
  refine count_prime_induction w hb nb
    (fun q => CountDvd Q e o q b → CongruentCount Q e o l q e) ?_ ?_ (cd_self w hb)
  · intro q qe _
    exact residue_of_row w hl nl (count_move w (count_one w) (am_rev qe)) qe
  intro p q r hp hq _ ih pq rb
  have pb := cd_trans w (show CountDvd Q e o p r from ⟨q,hq,pq⟩) rb
  have qb := cd_trans w (show CountDvd Q e o q r from ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩) rb
  have pr : TurnRoot Q e o p := ⟨x,a,s,hx,xx,ae,cd_trans w pb bs⟩
  have pe := ((count_prime_root_iff w hp two three four).mp pr).resolve_left
    (fun pd => odd (cd_move w pb pd am_refl))
  exact residue_mul w hl nl pe (ih qb) pq am_one_left

/-- A count one step below a multiple of four is odd. A turn root
    would then make its successor congruent to two modulo four. -/
theorem op_no_turn (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (_hn : rc_count Q e o n)
    (bn : IntrinsicSum Q b e n) (ln : CountDvd Q e o l n) : ¬ TurnRoot Q e o b := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have dn := cd_trans w (show CountDvd Q e o d l from ⟨d,hd,op_four w two three four⟩) ln
  have odd : ¬ CountDvd Q e o d b := by
    intro db
    obtain ⟨j,hj,dj⟩ := cd_diff w hd one db dn bn
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  intro root
  have be := op_odd_divisor_class w two three four hb odd root
  have nd' := residue_add_right w hl nl be one bn two
  exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
    (residue_dvd_transport w hl nd' ln)

#print axioms op_odd_divisor_class
#print axioms op_no_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
