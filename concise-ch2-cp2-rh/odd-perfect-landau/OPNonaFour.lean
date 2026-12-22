import OPNonaSquare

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

/-- Nine is one step above twice four. -/
theorem op_nona_eight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t n) (dl : am_mul Q e o d l g) : IntrinsicSum Q g e n := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨i,_,dt⟩ := cd_mul w hd ht
  exact bezout_translate w three (ag_distrib w four dt (am_one_right w (cd_axis w hd)) dl)
    (ad_right w (an_group w) three dt am_one_left tt)

/-- The reading at three to the fourth contains eleven, which
    misses the unit class shared by every power of p. -/
theorem op_nona_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t n) (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pow : rpow_at Q e o p k a) (square : rpow_at Q e o t l x)
    (scan : DivisorRead Q e o x i v) (va : CountDvd Q e o v a) : False := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hn := count_mul w ht ht tt
  obtain ⟨r,dr⟩ := (an_group w).reversible.toProbeSum.total n d
  have hr := count_add w hn hd dr
  obtain ⟨b,c,nb,nc,cv⟩ := op_nona_square w two three four tt square scan
  have rr := op_nona_eleven w two three four hn dr nb nc cv
  obtain ⟨z,pz⟩ := op_local_factor w hp pow hr (cd_trans w ⟨r,hr,rr⟩ va)
  have re := op_multiple_return w hp.1 hl nl (rpow_one w (cd_axis w hp.1)) pz
    ⟨z,rpow_count pz,am_one_left⟩ pl
  obtain ⟨g,_,dl⟩ := cd_mul w hd hl
  have ge := op_nona_eight w two three four tt dl
  have rt := az_rotate w ge (an_swap w three) dr
  have tr := residue_add_multiple w ht hl nl hd (aq_comm w dl (cd_axis w hl)) (an_swap w rt)
  have et := residue_trans w hl (residue_symm re) (residue_symm tr)
  have nd := roc_live w (count_one w) two
  exact fixed_small_nonmultiple w hl nl hd nd ⟨d,hd,nd,az_rotate w three two four⟩
    (residue_gap_dvd w hl hd (an_swap w three) et)

#print axioms op_nona_eight
#print axioms op_nona_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
