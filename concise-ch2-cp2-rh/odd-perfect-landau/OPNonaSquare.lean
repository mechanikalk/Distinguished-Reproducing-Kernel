import OPSeptLimit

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

/-- Two steps of the repeated scan take the sum at nine
    to nine times that sum plus four. -/
theorem op_nona_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t n) (square : rpow_at Q e o t l x)
    (scan : DivisorRead Q e o x i v) :
    ∃ b c, IntrinsicSum Q n l b ∧ am_mul Q e o n b c ∧ IntrinsicSum Q c l v := by
  have law := an_group w
  have ht := count_prime_three w two three
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have hn := count_mul w ht.1 ht.1 tt
  have nn := aq_live w tt ht.2.1 ht.2.1
  obtain ⟨j,b,base,_,hb,_⟩ := divisor_read_exists w hn nn
  obtain ⟨g,r,tg,pr,re⟩ := op_square_terms w two ht sq base am_refl
  have tl := am_move w pr am_refl (law.single tg four) am_refl
  have nt := ag_distrib w four tt (am_one_right w (cd_axis w ht.1)) tl
  have nl := az_rotate w nt four re
  obtain ⟨m,hm,tn⟩ := cd_mul w ht.1 hn
  have cube := rpow_succ sq three tn
  obtain ⟨k,u,next,_⟩ := divisor_read_exists w hm (aq_live w tn ht.2.1 nn)
  have free : ¬ CountDvd Q e o t e := by
    rintro ⟨z,hz,tz⟩
    exact ht.2.2.1 (factor_one w ht.1 hz tz).1
  obtain ⟨s,tb,se⟩ := op_recurrence w ht cube free (am_one_right w (cd_axis w hm)) tn
    (readings_unit w).1 base next
  obtain ⟨y,tu,ye⟩ := op_recurrence w ht square free
    (am_one_right w (cd_axis w (count_read_counts w scan.2).1)) ((rpow_step w cube four).mp square)
    (readings_unit w).1 next scan
  obtain ⟨c,_,ts⟩ := cd_mul w ht.1 (count_mul w ht.1 hb tb)
  have ct := ag_distrib w se ts (am_one_right w (cd_axis w ht.1)) tu
  exact ⟨b,c,nl,am_compose w tt tb ts,az_rotate w ct four ye⟩

/-- Complete the square at eleven. -/
theorem op_nona_eleven (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hn : rc_count Q e o n) (na : IntrinsicSum Q n d a)
    (nb : IntrinsicSum Q n l b) (nc : am_mul Q e o n b c) (cv : IntrinsicSum Q c l v) :
    am_mul Q e o a a v := by
  have hd := rc_succ (count_one w) two
  have ha := count_add w hn hd na
  have dd := op_four w two three four
  have ab := bezout_translate w ((ri_double w two).mp dd) na nb
  obtain ⟨x,_,nx⟩ := cd_mul w hn ha
  obtain ⟨y,_,ny⟩ := cd_mul w hn hd
  have xy := ag_distrib w ab nx ny nc
  obtain ⟨z,_,dz⟩ := cd_mul w hd ha
  have yz := ag_distrib w na (aq_comm w ny (cd_axis w hd)) dd dz
  obtain ⟨u,_,aa⟩ := cd_mul w ha ha
  have eq := (an_group w).single (ad_right w (an_group w) na nx dz aa) (az_rotate w xy yz cv)
  exact am_move w aa am_refl am_refl eq

#print axioms op_nona_square
#print axioms op_nona_eleven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
