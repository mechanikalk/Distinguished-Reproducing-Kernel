import OPOctBoundResidual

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

/-- With five removed, a full square x supplies three. Its gap
    bounds x by twice p times the reading at v = r / x. Thus
    a ≤ r ≤ 4pv², contradicting the return bound at v. -/
theorem op_oct_five {F N L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p t)
    (pt : CongruentCount Q e o t p e) (fp : Within Q e o F p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (nb : am_mul Q e o N b m) (om : ¬ CountDvd Q e o d m)
    (ke : IntrinsicSum Q k e L) (gg : am_mul Q e o F F g) (big : Within Q e o g L)
    (fr : am_mul Q e o F r m) (nr : CountDvd Q e o N r)
    (base : DivisorRead Q e o r j u) (ta : am_mul Q e o t a u) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hN := count_mul w ht.1 ht.1 tt
  have hr := (count_read_counts w base.2).1
  have rm : CountDvd Q e o r m := ⟨F,rc_succ hl five,aq_comm w fr (cd_axis w hr)⟩
  have or' : ¬ CountDvd Q e o d r := fun dr => om (cd_trans w dr rm)
  obtain ⟨q,x,i,z,_,_,v,c,s,_,_,y,hq,_,qt,_,_,full,qq,second,_,_,_,xv,free,nv,_,rest,
      _,_,ca,ec,hy,yy⟩ := op_tri_take w two three hp odd ne (rpow_zero (cd_axis w ht.1))
        (am_one_right w (cd_axis w ht.1)) pow ta base or'
        (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt) nr
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  have sa := cd_move w ca (am_rev (am_congr w ec am_one_left am_refl am_refl)) am_refl
  have vm := cd_trans w (show CountDvd Q e o v r from
    ⟨x,(count_read_counts w second.2).1,aq_comm w xv (cd_axis w hv)⟩) rm
  have zs := (op_chain_product w hq full free xv second rest base).2
  obtain ⟨V,vv⟩ := plus v v
  obtain ⟨ar,sv⟩ := op_oct_residual w two three four five tt first nb fr ta second xv zs hv hs vv
  obtain ⟨B,hB,tb⟩ := cd_mul w ht.1 (count_read_counts w first.2).2.2
  have xb := op_power_cancel w hq full ht.1 hB (op_distinct_free w ht hq (fun tq => qt (am_rev tq)))
    (op_reassociate w tt tb nb) (cd_trans w (show CountDvd Q e o x r from ⟨v,hv,xv⟩) rm)
  have ns := within_trans w (divisor_within w hN rest.1 nv) (op_sum_bound w rest)
  have dp := op_twice w (count_one w) hp.2.1 ⟨p,hp.1,am_one_left⟩ hp.2.2.1 two
  obtain ⟨P',_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨D',nn⟩ := plus N N
  obtain ⟨T,pp⟩ := plus P' P'
  have low := op_mul_limits w hp.1 hN dp ns ((ri_double w two).mpr nn) ps
  have xt := op_sept_gap_limit w ht hp pow first hq full second hs tb xb zs ta ps tt nn low qq
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ pp
  obtain ⟨X',hX,cc⟩ := cd_mul w hv hv
  obtain ⟨Y,hY,px⟩ := cd_mul w hp.1 hX
  obtain ⟨Z,_,ly⟩ := cd_mul w hl hY
  have cap := op_sept_cap w two three four hp.1 hv xv sv vv ps pp xt cc px ly
  have gap := op_oct_growth w two three four five tt hp pt fp pow first nb om ke gg big
    vm rest sa hy yy cc px ly
  exact read_no_back w gap (within_trans w ar cap)

#print axioms op_oct_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
