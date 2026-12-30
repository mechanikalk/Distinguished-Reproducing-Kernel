import OPFiveFactor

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

/-- Obtain a prime above any bound in the class of four modulo
    five with a root of minus one. Choose n in the class of two
    and exclude small primes from the norm of n times (n² + 2). -/
theorem op_five_outside (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hm : rc_count Q e o m) :
    ∃ p, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      CongruentCount Q e o q p l ∧ TurnRoot Q e o p := by
  have prime := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨n,hn,_,_,nd,all⟩ := op_match w prime.1 prime.2.1 hm hd
  obtain ⟨a,b,c,s,y,u,v,n2,ae,be,hs,se,bc,nc,yy,z,ve,bs⟩ := op_five_identity w hn
  have hb := rc_succ (count_mul w hn hn n2) ae
  have hc := rc_succ hb be
  have hy := count_mul w hn hc nc
  have al := residue_mul w prime.1 prime.2.1 nd nd n2 (op_four w two three four)
  have bq := residue_add_right w prime.1 prime.2.1 al one ae five
  have qb := residue_dvd_transport w prime.1 (residue_symm bq) (cd_self w prime.1)
  obtain ⟨j,hj,qj⟩ := cd_trans w qb (show CountDvd Q e o b u from ⟨c,hc,bc⟩)
  obtain ⟨r,sq⟩ := (an_group w).reversible.toProbeSum.total s q
  have ul := bezout_translate w (an_swap w five) se sq
  have sr := residue_add_multiple w hs prime.1 prime.2.1 one (am_one_right w (cd_axis w prime.1)) sq
  have lr := residue_add_multiple w hl prime.1 prime.2.1 hj qj (an_swap w ul)
  obtain ⟨p,hp,ps,pl⟩ := op_five_factor w two three four five hb be bc hs se
    (residue_trans w prime.1 sr (residue_symm lr))
  have pz := cd_trans w ps (show CountDvd Q e o s z from ⟨b,hb,aq_comm w bs (cd_axis w hs)⟩)
  refine ⟨p,hp,(op_bound w hp.1 hm).resolve_left ?_,pl,y,v,z,hy,yy,ve,pz⟩
  intro pm
  have miss : ¬ CountDvd Q e o p q := by
    rintro ⟨i,hi,pi⟩
    have ie := (prime.2.2.2 p i hp.1 hi pi).resolve_left hp.2.2.1
    have qp := am_congr w pi (am_one_right w (cd_axis w hp.1)) am_refl ie
    exact fixed_small_nonmultiple w prime.1 prime.2.1 hl (roc_live w ht four)
      ⟨e,one,am_one_live w,five⟩
      (residue_dvd_transport w prime.1 pl (cd_move w (cd_self w prime.1) am_refl qp))
  have py := cd_trans w (all p hp pm miss) (show CountDvd Q e o n y from ⟨c,hc,nc⟩)
  have pv := cd_trans w py (show CountDvd Q e o y v from ⟨y,hy,yy⟩)
  obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 one pv pz ve
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

#print axioms op_five_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
