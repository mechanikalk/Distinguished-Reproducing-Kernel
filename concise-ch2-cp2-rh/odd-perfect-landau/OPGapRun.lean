import OPGapBlock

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

/-- Each step retains the previous congruence. Thus one progression
    blocks all the indicated divisors at the same input. -/
theorem op_gap_run (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k) :
    ∃ j r, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o r ∧
      ∀ x u, rc_count Q e o x → CongruentCount Q e o j x r → IntrinsicSum Q x x u →
        CongruentCount Q e o m x a ∧
        ∀ g z, rc_count Q e o g → Within Q e o g k → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hk (fun b => ∃ j r, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o r ∧
    ∀ x u, rc_count Q e o x → CongruentCount Q e o j x r → IntrinsicSum Q x x u →
      CongruentCount Q e o m x a ∧
      ∀ g z, rc_count Q e o g → Within Q e o g b → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z)
    ?_ ?_
  · intro b bo
    obtain ⟨j,r,hj,nj,hr,test⟩ := op_gap_block w two three four hm nm ha (rc_null bo)
    refine ⟨j,r,hj,nj,hr,?_⟩
    intro x u hx xr xu
    obtain ⟨y,ub⟩ := plus u b
    refine ⟨(test x u y hx xr xu ub).1,?_⟩
    rintro g z hg ⟨c,hc,gc⟩ ug
    have go := (ro_proper w (roc_nonnegative w hg) (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl bo).mp gc)).1
    exact (test x u z hx xr xu ((ag_rows w am_refl (am_trans go (am_rev bo)) am_refl).mp ug)).2
  rintro b c hb ⟨j,r,hj,nj,hr,test⟩ bc
  obtain ⟨i,y,hi,ni,hy,step⟩ := op_gap_block w two three four hj nj hr (rc_succ hb bc)
  refine ⟨i,y,hi,ni,hy,?_⟩
  intro x u hx xy xu
  obtain ⟨q,uc⟩ := plus u c
  obtain ⟨old,all⟩ := test x u hx (step x u q hx xy xu uc).1 xu
  refine ⟨old,?_⟩
  intro g z hg gc ug
  rcases odd_upper w bc gc with gb|same
  · exact all g z hg gb ug
  exact (step x u z hx xy xu ((ag_rows w am_refl same am_refl).mp ug)).2

/-- Every bound can be exceeded without losing any of the exclusions
    or the original residue. -/
theorem op_gap_far (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    ∃ x u, rc_count Q e o x ∧ Smaller Q e o b x ∧ IntrinsicSum Q x x u ∧
      CongruentCount Q e o m x a ∧
      ∀ g z, rc_count Q e o g → Within Q e o g k → IntrinsicSum Q u g z → ¬ TurnRoot Q e o z := by
  obtain ⟨j,r,hj,nj,hr,all⟩ := op_gap_run w two three four hm nm ha hk
  obtain ⟨x,hx,_,bx,xr,_⟩ := op_match w hj nj hb hr
  obtain ⟨u,xu⟩ := (an_group w).reversible.toProbeSum.total x x
  exact ⟨x,u,hx,bx,xu,all x u hx xr xu⟩

#print axioms op_gap_run
#print axioms op_gap_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
