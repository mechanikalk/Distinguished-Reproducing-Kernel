import OPSmallSpecial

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

/-- Two nonunit factors of seven would each contain an odd prime.
    Their product would then reach at least three times three. -/
theorem op_seven_prime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (seven : IntrinsicSum Q t l r) : CountPrime Q e o r := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,five⟩ := plus t d
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht
  have six := ad_right w (an_group w) two am_one_left am_one_left dt
  have ir := bezout_translate w four six seven
  have nr := roc_live w hi ir
  have ni := aq_live w dt (roc_live w one two) (roc_live w hd three)
  have ne : ¬ SameRow Q r e := fun re => ni (rc_injective w ir
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 re)
  have odd : ¬ CountDvd Q e o d r := by
    intro dr
    obtain ⟨v,hv,dv⟩ := cd_diff w hd one ⟨t,ht,dt⟩ dr ir
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
  apply (count_split w (rc_succ hi ir) nr ne).resolve_right
  rintro ⟨x,y,hx,hy,xy,xe,ye⟩
  have lower : ∀ z, rc_count Q e o z → (¬ SameRow Q z o) → (¬ SameRow Q z e) →
      CountDvd Q e o z r → Within Q e o t z := by
    intro z hz nz ze zr
    obtain ⟨q,hq,qz⟩ := count_prime_factor w hz nz ze
    have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w (cd_trans w dq qz) zr)
    exact within_trans w (op_odd_prime_gap w two three five hq oq).1 (divisor_within w hq.1 nz qz)
  have tx := lower x hx (fun xo => nr ((am_zero w xy).mpr (.inl xo))) xe ⟨y,hy,xy⟩
  have ty := lower y hy (fun yo => nr ((am_zero w xy).mpr (.inr yo))) ye
    ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩
  obtain ⟨u,_,tu⟩ := cd_mul w ht hy
  obtain ⟨v,_,tt⟩ := cd_mul w ht ht
  have ur : Within Q e o u r := op_target_bound w hy tx tu xy
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have vr := op_target_bound w ht ty tt (aq_comm w tu (cd_axis w hy)) ur
  have iv := ad_right w (an_group w) three dt am_one_left tt
  exact read_no_back w ⟨d,hd,roc_live w one two,bezout_translate w (an_swap w three) ir iv⟩ vr

/-- At odd multiplicity of thirteen, seven divides the full power
    reading because thirteen plus one is twice seven. -/
theorem op_thirteen (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (seven : IntrinsicSum Q t l r) (ll : IntrinsicSum Q l l a)
    (la : IntrinsicSum Q l a b) (be : IntrinsicSum Q b e p)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (tk : CountMultiplicity Q e o p n k) (ok : ¬ CountDvd Q e o d k) :
    CountDvd Q e o r n := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hr := op_seven_prime w two three four seven
  have pn := (multiplicity_support w hp tk).mpr (fun ko => ok (cd_zero w hd ko))
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,five⟩ := plus t d
  obtain ⟨i,six⟩ := plus t t
  have le := bezout_translate w two four five
  have mi := bezout_translate w three five six
  have ir := bezout_translate w four six seven
  have ra := bezout_translate w four (an_swap w seven) ll
  have rb := az_rotate w ra (an_swap w le) (an_swap w la)
  have rp := az_rotate w rb mi be
  have di := cd_add w (show CountDvd Q e o d l from ⟨d,hd,op_four w two three four⟩)
    (cd_self w hd) (bezout_translate w (an_swap w three) four six)
  have oddr : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w (cd_add w dr di rp) pn)
  have pr : ¬ SameRow Q p r := fun eq => read_no_back w
    ⟨i,count_add w ht ht six,roc_live w (count_add w ht hd five) mi,rp⟩
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  obtain ⟨z,pe⟩ := plus p e
  have rz := cd_add w (cd_self w hr.1) (cd_self w hr.1) (az_rotate w rp ir pe)
  obtain ⟨j,x,_,h,y,_,_,tj,pow,_,_,power,_⟩ := op_split_read w hp read
  have jk := tally_unique w (hit_weight w p) tj tk
  have oj : ¬ CountDvd Q e o d j := fun dj => ok (cd_move w dj am_refl jk)
  obtain ⟨u,ju⟩ := plus j e
  have ud := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two (rpow_count pow) oj) (count_one w) ju two
  have du := residue_dvd_transport w hd (residue_symm ud) (cd_self w hd)
  have ry := (op_minus_hit w two hp hr oddr pe rz pow power ju).mpr du
  exact (op_incoming w two read perfect hr oddr).mpr ⟨p,j,x,h,y,hp,pn,pr,tj,pow,power,ry⟩

#print axioms op_seven_prime
#print axioms op_thirteen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
