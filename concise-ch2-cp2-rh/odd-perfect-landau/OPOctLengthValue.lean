import OPOctBack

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

/-- The reading x at nine satisfies x²+1 = (x+4)(9+1).
    Its two factors contain the two possible exceptional primes. -/
theorem op_oct_length_value {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (pick : SameRow Q s F ∨ IntrinsicSum Q s e E)
    (scan : DivisorRead Q e o N c x) (xx : am_mul Q e o x x i)
    (ie : IntrinsicSum Q i e z) : CountDvd Q e o s z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hn := count_mul w ht.1 ht.1 tt
  have hx := (count_read_counts w scan.2).2.2
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  obtain ⟨q,u,tq,qu,ue⟩ := op_square_terms w two ht sq scan am_refl
  have tu := am_move w qu am_refl (law.single tq four) am_refl
  have nt := ag_distrib w four tt (am_one_right w (cd_axis w ht.1)) tu
  have nx := az_rotate w nt four ue
  obtain ⟨j,ne⟩ := plus N e
  obtain ⟨r,xl⟩ := plus x l
  have hj := rc_succ hn ne
  have hr := count_add w hx hl xl
  have jt := bezout_translate w (an_swap w four) ne nx
  obtain ⟨a,_,ta⟩ := cd_mul w ht.1 (count_mul w ht.1 hl tu)
  obtain ⟨b,_,tx⟩ := cd_mul w ht.1 hx
  obtain ⟨g,_,lj⟩ := cd_mul w hl hj
  have at' := ag_distrib w ue ta (am_one_right w (cd_axis w ht.1)) tx
  have al := ag_distrib w ne (aq_comm w (am_compose w tt tu ta) (cd_axis w hl))
    (am_one_right w (cd_axis w hl)) lj
  have bg := bezout_translate w four at' al
  obtain ⟨v,_,xj⟩ := cd_mul w hx hj
  have vb := ag_distrib w jt xj (aq_comm w tx (cd_axis w hx)) xx
  obtain ⟨y,_,rj⟩ := cd_mul w hr hj
  have yz := law.single (ad_right w law xl xj lj rj) (az_rotate w vb bg ie)
  have rz := am_move w rj am_refl am_refl yz
  obtain ⟨n,_,dl⟩ := cd_mul w hd hl
  have en := op_nona_eight w two three four tt dl
  rcases pick with sf|se
  · obtain ⟨h,_,df⟩ := cd_mul w hd (rc_succ hl five)
    have hj' := law.single (ag_distrib w five dl (am_one_right w (cd_axis w hd)) df)
      (az_rotate w en two ne)
    have sj : CountDvd Q e o s j :=
      ⟨d,hd,am_move w (aq_comm w df (cd_axis w (rc_succ hl five))) (am_rev sf) am_refl hj'⟩
    exact cd_trans w sj ⟨r,hr,aq_comm w rz (cd_axis w hj)⟩
  have nr := az_rotate w nx ((ri_double w two).mp dl) xl
  have re := bezout_translate w en nr ((ri_double w two).mp de)
  exact ⟨j,hj,am_move w rz (rc_injective w re se am_refl) am_refl am_refl⟩

#print axioms op_oct_length_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
