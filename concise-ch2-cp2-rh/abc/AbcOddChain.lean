import AbcOddStep
import AbcOddStart
import AbcOddLength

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

/-- At step i the height is N^(2^i). Its predecessor is eight
    times 2^i times v. The last factor is odd. -/
def AbcOddPart (Q : X → X → Prop) (e o d E N i u b c v : X) : Prop :=
  rpow_at Q e o d i u ∧ rpow_at Q e o N u c ∧
  rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ (¬ CountDvd Q e o d v) ∧
  IntrinsicSum Q e b c ∧ ∃ g, am_mul Q e o E u g ∧ am_mul Q e o g v b

/-- Each squaring adds a new odd nonunit coprime to the entire
    predecessor. Thus the radical of the odd part gains a prime. -/
theorem abc_chain_length (w : rw_marked Q e o f M D P) {E N : X}
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (dd : am_mul Q e o d d h) (dh : am_mul Q e o d h E)
    (tt : am_mul Q e o t t N) (hi : rc_count Q e o i) :
    ∃ u b c v r j, AbcOddPart Q e o d E N i u b c v ∧ CountDvd Q e o h b ∧
      AbcRadical Q e o v r ∧ CountLength Q e o r j ∧ Within Q e o i j := by
  have prime := abc_leg_two_prime w two
  have hd := prime.1
  have nd := prime.2.1
  have hh := count_mul w hd hd dd
  have hE := count_mul w hd hh dh
  have nE := aq_live w dh nd (aq_live w dd nd nd)
  have ht := rc_succ hd three
  have hN := count_mul w ht ht tt
  refine rc_induct hi (fun a => ∃ u b c v r j, AbcOddPart Q e o d E N a u b c v ∧
    CountDvd Q e o h b ∧ AbcRadical Q e o v r ∧ CountLength Q e o r j ∧ Within Q e o a j) ?_ ?_
  · intro a ao
    have odd : ¬ CountDvd Q e o d e := by
      rintro ⟨q,hq,dq⟩
      exact prime.2.2.1 (factor_one w hd hq dq).1
    have mult := am_one_right w (cd_axis w hE)
    refine ⟨e,E,N,e,e,a,⟨rpow_null (cd_axis w hd) ao am_refl,rpow_one w (cd_axis w hN),
      count_one w,am_one_live w,odd,abc_odd_start w two three dd dh tt,E,mult,mult⟩,
      ⟨d,hd,aq_comm w dh (cd_axis w hh)⟩,⟨count_one w,?_⟩,
      tally_start am_refl ao,abc_within_self w a⟩
    intro s hs
    exact ⟨fun es _ _ _ _ pe => cd_trans w pe es,fun _ => ⟨s,hs,am_one_left⟩⟩
  rintro a A _ ⟨u,b,c,v,r,j,⟨du,nc,hv,nv,odd,eb,g,eu,gv⟩,even,rad,len,⟨k,hk,ak⟩⟩ aA
  have hu := abc_power_count w hd du
  have hc := abc_power_count w hN nc
  have hg := count_mul w hE hu eu
  have hb := count_mul w hg hv gv
  have nb := aq_live w gv (aq_live w eu nE (abc_power_live w hd nd du)) nv
  obtain ⟨X',_,cc⟩ := cd_mul w hc hc
  obtain ⟨l,p,y,_,dp,hp,np,ne,cop,bl,ey,hy⟩ := abc_odd_step w two dd hb nb eb even cc
  have vb : CountDvd Q e o v b := ⟨g,hg,aq_comm w gv (cd_axis w hv)⟩
  have vp : CountCoprime Q e o v p :=
    fun s hs sv sp => cop s hs (cd_trans w sv vb) sp
  obtain ⟨V,hV,vV⟩ := cd_mul w hv hp
  have no : ¬ CountDvd Q e o d V := by
    intro hit
    have db := cd_trans w (show CountDvd Q e o d h from ⟨d,hd,dd⟩) even
    exact prime.2.2.1 (cop d hd db ((count_euclid w prime hv hp vV hit).resolve_left odd))
  obtain ⟨s,J,L,Vs,sl,jJ,JL⟩ := abc_odd_length w hv nv hp np ne vp vV rad len
  have AJ : Within Q e o A J :=
    ⟨k,hk,an_swap w (az_rotate w (an_swap w ak) aA jJ)⟩
  obtain ⟨U,hU,dU⟩ := cd_mul w hd hu
  obtain ⟨G,_,eU⟩ := cd_mul w hE hU
  have gd := am_compose w eu (aq_comm w dU (cd_axis w hu)) eU
  exact ⟨U,y,X',V,s,L,⟨rpow_succ du aA dU,rpow_add w nc nc ((ri_double w two).mp dU) cc,
    hV,aq_live w vV nv np,no,ey,G,eU,aq_quad w gv dp gd vV bl⟩,hy,Vs,sl,within_trans w AJ JL⟩

#print axioms AbcOddPart
#print axioms abc_chain_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
