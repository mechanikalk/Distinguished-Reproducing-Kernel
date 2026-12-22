import OPCapReturn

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


/-- If the two counts agree up to sign and have different rows,
    their sum reaches the modulus. -/
theorem op_cap_signed (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : IntrinsicSum Q a b s) (ne : ¬ SameRow Q a b)
    (same : CongruentCount Q e o y a b ∨ ∃ z, IntrinsicSum Q a b z ∧ CountDvd Q e o y z) :
    Within Q e o y s := by
  rcases same with eq|⟨z,az,yz⟩
  · refine (op_bound w hy (count_add w ha hb ab)).resolve_right fun sy => ne ?_
    exact residue_small_eq w hy ha hb (op_limit_strict w ha hy ⟨b,hb,ab⟩ sy)
      (op_limit_strict w hb hy ⟨a,ha,an_swap w ab⟩ sy) eq
  apply divisor_within w hy _ (cd_move w yz am_refl ((an_group w).single az ab))
  intro so
  obtain ⟨ao,bo⟩ := ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl so).mp ab)
  exact ne (am_trans ao (am_rev bo))

/-- C is at most half of Y. The corrections a and b are both
    multiples of g strictly below half of Y. A returned C+a=b
    modulo Y would make C itself a multiple of g. -/
theorem op_cap_tiny (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (hg : rc_count Q e o g) (hc : rc_count Q e o c)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (cc : IntrinsicSum Q c c i) (iy : Within Q e o i y)
    (jj : IntrinsicSum Q j j l) (ly : Smaller Q e o l y)
    (aj : Within Q e o a j) (bj : Within Q e o b j)
    (ga : CountDvd Q e o g a) (gb : CountDvd Q e o g b)
    (ca : IntrinsicSum Q c a s) (sb : CongruentCount Q e o y s b) :
    CountDvd Q e o g c := by
  have hs := count_add w hc ha ca
  have sy := (op_bound w hy hs).resolve_left fun ys => by
    have cj := within_trans w ((op_shift w cc ca).mp (within_trans w iy ys)) aj
    exact read_no_back w ly (within_trans w ys (op_limit_add w cj aj ca jj))
  obtain ⟨r,hr,ar⟩ := aj
  have hj := count_add w ha hr ar
  have bl := within_trans w bj ⟨j,hj,jj⟩
  have eq := residue_small_eq w hy hs hb sy (op_limit_strict w hb hy bl ly) sb
  exact cd_diff w hg hc ga (cd_move w gb am_refl (am_rev eq)) (an_swap w ca)

/-- Both signs force the same divisibility. The folded difference
    has its two entries in the interval of the preceding lemma. -/
theorem op_cap_signs (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (hg : rc_count Q e o g) (hc : rc_count Q e o c)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (cc : IntrinsicSum Q c c i) (iy : Within Q e o i y)
    (jj : IntrinsicSum Q j j l) (ly : Smaller Q e o l y)
    (aj : Within Q e o a j) (bj : Within Q e o b j)
    (ga : CountDvd Q e o g a) (gb : CountDvd Q e o g b)
    (hb' : IntrinsicSum Q h b s) (sa : CongruentCount Q e o y s a)
    (same : CongruentCount Q e o y c h ∨ ∃ z, IntrinsicSum Q c h z ∧ CountDvd Q e o y z) :
    CountDvd Q e o g c := by
  have plus := (an_group w).reversible.toProbeSum.total
  rcases same with eq|⟨z,ch,r,hr,yr⟩
  · obtain ⟨t,cb⟩ := plus c b
    exact op_cap_tiny w hy hg hc hb ha cc iy jj ly bj aj gb ga cb
      (residue_trans w hy (residue_add_right w hy ny eq hb cb hb') sa)
  obtain ⟨t,ca⟩ := plus c a
  obtain ⟨u,cs⟩ := plus c s
  have zu := bezout_translate w hb' ch cs
  have tu := residue_add_right w hy ny (residue_symm sa) hc (an_swap w ca) (an_swap w cs)
  exact op_cap_tiny w hy hg hc ha hb cc iy jj ly aj bj ga gb ca
    (residue_trans w hy tu (residue_symm (residue_add_multiple w hb hy ny hr yr (an_swap w zu))))

#print axioms op_cap_signed
#print axioms op_cap_tiny
#print axioms op_cap_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
