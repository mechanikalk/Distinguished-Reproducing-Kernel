import OPHeptMin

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
variable {F L N U : X}

/-- For r = 3 dividing p+1 the row j+1 contains three.
    Its first possible even multiple is six. Equality would
    put five in the odd reading of a power of three. Thus
    another three fits, giving eight at or below j. -/
theorem op_nine_gap_back (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (pe : IntrinsicSum Q p e q) (rq : CountDvd Q e o r q)
    (rt : SameRow Q r t) (oj : ¬ CountDvd Q e o d j)
    (tt : am_mul Q e o t t N) (ld : am_mul Q e o L d n) : Within Q e o n j := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have de := (ag_rows w am_refl am_refl (am_rev rt)).mp three
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨x,_,db⟩ := cd_mul w hd hb
  obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
  have xe := op_geometric w hr pow power de ra db
  obtain ⟨u,_,qj⟩ := cd_mul w (rc_succ hp.1 pe) hj
  obtain ⟨c,_,rb⟩ := cd_mul w hr.1 hb
  obtain ⟨z,je⟩ := plus j e
  obtain ⟨v,yu⟩ := plus y u
  have bj := ad_right w law pe pj am_one_left qj
  have xb := ad_right w law de db am_one_left rb
  have rv := cd_add w (show CountDvd Q e o r y from ⟨a,ha,ra⟩) (cd_trans w rq ⟨j,hj,qj⟩) yu
  have cz := raq_medial w xe bj xb (an_swap w je) yu
  have rz := cd_diff w hr.1 (rc_succ hj je) ⟨b,hb,rb⟩ rv cz
  have diff : ¬ SameRow Q z r := fun zr =>
    oj (cd_move w (cd_self w hd) am_refl (rc_injective w de je (am_rev zr)))
  have rd := (ag_rows w (am_rev rt) am_refl am_refl).mp five
  obtain ⟨g,rr⟩ := plus r r
  have fg := (rc_add_step w de rd).mp rr
  have gz := op_twice w hr.1 (roc_live w hj je) rz diff rr
  obtain ⟨m,hm,fm⟩ := (op_shift w (an_swap w fg) (an_swap w je)).mp gz
  have nm : ¬ SameRow Q m o := by
    intro mo
    have dj := (ag_rows w am_refl am_refl ((rc_add_zero w mo).mp fm)).mp (an_swap w rd)
    have jb : CountDvd Q e o j b := ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
    exact (op_seven_small w two three four five hr odd pow power ob jb de dj tt).1
      (cd_move w (cd_self w hr.1) am_refl rt)
  have gm := bezout_translate w fm (an_swap w fg) (an_swap w je)
  have rm := cd_diff w hr.1 hm (cd_add w (cd_self w hr.1) (cd_self w hr.1) rr) rz gm
  have tm := divisor_within w ht nm (cd_move w rm rt am_refl)
  have ll := (ri_double w two).mp (aq_comm w ld (cd_axis w hd))
  have ft := bezout_translate w (an_swap w four) (bezout_translate w two four five) ll
  exact (op_shift w ft fm).mpr tm

#print axioms op_nine_gap_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
