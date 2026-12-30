import AbcLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j l m n p q r u x y : X}

/-- Each step in the power graph adds the entire multiplicity of the base. -/
theorem abc_block_power (w : rw_marked Q e o f M D P)
    (tx : CountMultiplicity Q e o p x i) (xp : rpow_at Q e o x l y)
    (il : am_mul Q e o i l a) : CountMultiplicity Q e o p y a := by
  have ri := ad_axis w il
  refine xp.2 (fun k b => ∀ t, am_mul Q e o i k t → CountMultiplicity Q e o p b t)
    ?_ ?_ a il
  · exact fun _ _ ko be _ ik => tally_start be ((am_zero w ik).mpr (.inr ko))
  intro k h b c ih kh xb t it
  obtain ⟨s,ik,_⟩ := am_total w ri k
  exact tally_product w tx (ih s ik) xb (an_swap w (ag_distrib w kh ik (am_one_right w ri) it))

/-- For l = m + 1, a remainder bounded by m cannot cover the gap
    between two distinct multiples of l. -/
theorem abc_block_bound (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (il : am_mul Q e o i l a) (jl : am_mul Q e o j l b)
    (br : IntrinsicSum Q b r c) (rm : Within Q e o r m)
    (ac : Within Q e o a c) : Within Q e o i j := by
  refine (abc_order w hi hj).resolve_right ?_
  rintro ⟨k,hk,nk,jk⟩
  obtain ⟨s,hs,se⟩ := (rc_cases hk).resolve_left nk
  have hl := rc_succ hm ml
  obtain ⟨v,_,kl⟩ := cd_mul w hk hl
  have lv := abc_mul_mono w (count_one w) hl
    (show Within Q e o e k from ⟨s,hs,an_swap w se⟩) (abc_within_self w l) am_one_left kl
  have g := an_group w
  have bv := ad_right w g jk jl kl il
  obtain ⟨t,ht,at'⟩ := ac
  obtain ⟨z,vt⟩ := g.reversible.toProbeSum.total v t
  have zr := g.cancel (az_rotate w bv vt at') br am_refl
  have vr : Within Q e o v r := ⟨t,ht,(ag_rows w am_refl am_refl zr).mp vt⟩
  exact read_no_back w ⟨e,count_one w,am_one_live w,ml⟩
    (within_trans w lv (within_trans w vr rm))

/-- If n = q^l d and each prime occurs in d fewer than l times,
    the divisors of q are exactly the bases whose l-th powers divide n. -/
theorem abc_block_order (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (qp : rpow_at Q e o q l u) (ud : am_mul Q e o u d n)
    (cap : AbcCap Q e o d m) (hx : rc_count Q e o x) (xp : rpow_at Q e o x l y) :
    CountDvd Q e o y n ↔ CountDvd Q e o x q := by
  have hl := rc_succ hm ml
  constructor
  · intro div
    have ny : ¬ SameRow Q y o := by
      obtain ⟨_,_,yt⟩ := div
      exact fun yo => nn ((am_zero w yt).mpr (.inl yo))
    obtain ⟨v,_,xm,_⟩ := rpow_total w xp.1 hm
    have nx : ¬ SameRow Q x o := fun xo => ny ((am_zero w ((rpow_step w xm ml).mp xp)).mpr (.inl xo))
    have order := (multiplicity_order w (abc_power_count w hx xp) ny hn nn).mp div
    refine (multiplicity_order w hx nx hq nq).mpr ?_
    intro p i j hp ti tj
    have hi := tally_output w (hit_weight w p) ti
    have hj := tally_output w (hit_weight w p) tj
    obtain ⟨r,tr⟩ := tally_exists w (hit_weight w p) hd nd
    obtain ⟨a,_,il⟩ := cd_mul w hi hl
    obtain ⟨b,_,jl⟩ := cd_mul w hj hl
    obtain ⟨c,br⟩ := (an_group w).reversible.toProbeSum.total b r
    have tc := tally_product w (abc_block_power w tj qp jl) tr ud br
    exact abc_block_bound w hi hj hm ml il jl br (cap p r hp tr)
      (order p a c hp (abc_block_power w ti xp il) tc)
  rintro ⟨t,ht,xt⟩
  obtain ⟨v,_,tp,_⟩ := rpow_total w (cd_axis w ht) hl
  exact cd_trans w ⟨v,abc_power_count w ht tp,(rpow_product w xt xp tp).mp qp⟩ ⟨d,hd,ud⟩

#print axioms abc_block_power
#print axioms abc_block_bound
#print axioms abc_block_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
