import OPFifthProduct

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


/-- Each sign gives a nonsquare. A common divisor of both divides
    twice the odd terms. An odd prime there would divide both i
    and its successor E since i=xj. -/
theorem op_fifth_signs {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x)
    (fx : Within Q e o F x) (xx : am_mul Q e o x x a) :
    ∃ y z H, rc_count Q e o y ∧ rc_count Q e o z ∧ am_mul Q e o y z H ∧
      OPFifthBlock Q e o a H ∧
      (¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u y) ∧
      (¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u z) ∧
      ∀ q, CountPrime Q e o q → (¬ CountDvd Q e o q d) →
        CountDvd Q e o q y → CountDvd Q e o q z → False := by
  have ha := count_mul w hx hx xx
  obtain ⟨b,hb,xa⟩ := cd_mul w hx ha
  obtain ⟨c,hc,xb⟩ := cd_mul w hx hb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ac⟩ := plus a c
  obtain ⟨j,xj⟩ := plus x b
  obtain ⟨E,ie⟩ := plus i e
  have hi := count_add w ha hc ac
  have hj := count_add w hx hb xj
  have hE := rc_succ hi ie
  obtain ⟨g,hg,ge⟩ := (rc_cases hx).resolve_left (fun xo => odd (cd_zero w (rc_succ (count_one w) two) xo))
  obtain ⟨k,hk,gj⟩ := cd_mul w hg hj
  obtain ⟨y,ke⟩ := plus k e
  obtain ⟨r,_,xr⟩ := cd_mul w hx hj
  have xi := am_move w xr am_refl am_refl ((an_group w).single (ag_distrib w xj xx xb xr) ac)
  have kj := ad_right w (an_group w) ge gj am_one_left xi
  have yj := bezout_translate w kj (an_swap w ke) (an_swap w ie)
  obtain ⟨m,bi⟩ := plus b i
  obtain ⟨n,xm⟩ := plus x m
  obtain ⟨z,ne⟩ := plus n e
  have ji := an_swap w (az_rotate w (an_swap w bi) (an_swap w xj) (an_swap w xm))
  have ej := bezout_translate w (an_swap w ji) (an_swap w ie) (an_swap w ne)
  have hy := rc_succ hk ke
  have hz := count_add w hE hj ej
  obtain ⟨H,_,yz⟩ := cd_mul w hy hz
  refine ⟨y,z,H,hy,hz,yz,op_fifth_product w hx xx xa xb ac xj ie hy yj ej yz,
    op_fifth_minus_gap w two three four five hx fx xx xa xb ac xj ie yj,
    op_fifth_plus_gap w two three four five hx odd fx xx xa xb ac bi xm ne,?_⟩
  intro q hq nd qy qz
  obtain ⟨u,jj⟩ := plus j j
  have qu := cd_diff w hq.1 (count_add w hj hj jj) qy qz (az_rotate w yj jj ej)
  have qj := (count_euclid w hq (rc_succ (count_one w) two) hj ((ri_double w two).mpr jj) qu).resolve_left nd
  have qi := cd_trans w qj (show CountDvd Q e o j i from ⟨x,hx,aq_comm w xi (cd_axis w hj)⟩)
  obtain ⟨v,hv,qv⟩ := cd_diff w hq.1 (count_one w) qi (cd_add w qy qj yj) ie
  exact hq.2.2.1 (factor_one w hq.1 hv qv).1

#print axioms op_fifth_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
