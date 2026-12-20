import AbcCutoff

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

variable {A B C : X → Prop}

/-- A small positive gap after the second application gives both
    the square estimate and one multiplier 2^k for each exponent.
    The multiplier s need not be minimal or reach the unit gap. -/
theorem abc_second_bound (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s v)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ga : Within Q e o g a) (gb : Within Q e o g b)
    (hit : AbcAccept Q e o a b A B C v g) (two : IntrinsicSum Q e e d) :
    (∀ u t, am_mul Q e o c c u → am_mul Q e o d v t → Within Q e o u t) ∧
    ∀ k m x y z, rpow_at Q e o d k m → AbcReading Q e o c s k m x y z → Within Q e o x z := by
  have hv := count_mul w hs hs ss
  obtain ⟨p,_,vg⟩ := cd_mul w hv hg
  have div := (abc_accept_iff w point ia ib ic hv hg vg).mp hit
  refine ⟨fun _ _ => abc_gap_size_square w point hs ns hg ng ga gb ss vg div two,?_⟩
  rintro k m x y z dk ⟨ck,⟨l,kl,sl⟩,my⟩
  obtain ⟨hc,_,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  obtain ⟨j,hj,ds⟩ := cd_mul w hd hs
  have cj := abc_gap_size w point hs ns hg ng ga gb ss vg div two ds
  obtain ⟨q,sk,hq,_⟩ := abc_power w hs ns (rpow_count ck)
  have hm := abc_power_count w hd dk
  obtain ⟨u,_,mq⟩ := cd_mul w hm hq
  have jk := (rpow_product w ds dk sk).mpr mq
  have qy := abc_power_step w hs hs ns (abc_within_self w s) (rpow_count ck) kl sk sl
  exact within_trans w (abc_power_mono w hc hj cj ck jk)
    (abc_mul_mono w hm (abc_power_count w hs sl) (abc_within_self w m) qy mq my)

/-- Above the explicit square threshold, an exceptional triple
    has no small positive gap at the second application. -/
theorem abc_large_outside (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s v)
    (two : IntrinsicSum Q e e d) (cc : am_mul Q e o c c u)
    (kl : IntrinsicSum Q k e l) (ck : rpow_at Q e o c k x)
    (sl : rpow_at Q e o s l y) (dl : rpow_at Q e o d l z)
    (yx : Smaller Q e o y x) (zu : Within Q e o z u) :
    AbcGapOutside Q e o a b A B C v := by
  intro g hg ng hit
  rcases abc_order w hg point.1 with ga|ag
  · rcases abc_order w hg point.2.1 with gb|bg
    · obtain ⟨hc,nc,_⟩ := abc_positive w point
      obtain ⟨t,_,dv⟩ := cd_mul w (rc_succ (count_one w) two) (count_mul w hs hs ss)
      have ut := (abc_second_bound w point ia ib ic hs ns ss hg ng ga gb hit two).1 u t cc dv
      exact (read_no_back w (abc_square_cutoff w hc nc hs ns two cc ss dv ut kl ck sl dl yx) zu).elim
    exact .inr bg
  exact .inl ag

/-- To realize the small-gap condition, every product with at
    most two visits per prime already works at the unit gap. -/
theorem abc_two_accept (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (two : IntrinsicSum Q e e d) (rr : am_mul Q e o r r v) :
    AbcCap Q e o n d ↔ AbcAccept Q e o a b A B C v e := by
  obtain ⟨_,_,hn,nn,hr,_⟩ := abc_positive w point
  exact (abc_square_iff w hn nn point.2.2.2.2.2.2.2 two rr).trans
    (abc_accept_unit w point ia ib ic (count_mul w hr hr rr)).symm

#print axioms abc_second_bound
#print axioms abc_large_outside
#print axioms abc_two_accept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
