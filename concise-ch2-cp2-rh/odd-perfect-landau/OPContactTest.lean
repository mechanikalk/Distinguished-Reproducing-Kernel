import OPClassLimit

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

/-- Each residual at a selected mark shares a prime divisor with y.
    The prime can depend on the mark. -/
def OPDivisorContact (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (y : X) : Prop :=
  ∀ p q, S p → OPNestRead Q e o d b p q →
    ∃ c, CountPrime Q e o c ∧ CountDvd Q e o c q ∧ CountDvd Q e o c y

/-- A prime in the least nonunit divisor is no larger than
    any prime in the whole count. -/
theorem op_contact_least (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (ne : ¬ SameRow Q q e) :
    ∃ c, CountPrime Q e o c ∧ CountDvd Q e o c q ∧
      ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r := by
  obtain ⟨m,hm,me,mq,least⟩ := op_least_image w hq nq ne
  have nm : ¬ SameRow Q m o := by
    obtain ⟨k,_,mk⟩ := mq
    exact fun mo => nq ((am_zero w mk).mpr (.inl mo))
  obtain ⟨c,hc,cm⟩ := count_prime_factor w hm nm me
  exact ⟨c,hc,cd_trans w cm mq,fun r hr rq =>
    within_trans w (divisor_within w hc.1 nm cm) (least r hr.1 hr.2.2.1 rq)⟩

/-- Compare y with one residual per row. A unit gcd gives a
    coprime witness. Otherwise a prime of the gcd works for
    every reading of that row. -/
theorem op_contact_decide {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q) (hy : rc_count Q e o y) :
    OPDivisorContact Q e o d b S y ∨
      ∃ p q, S p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y := by
  refine op_row_induct prod (fun U _ _ =>
    (∀ p, U p → ∃ q, OPNestRead Q e o d b p q) → OPDivisorContact Q e o d b U y ∨
      ∃ p q, U p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y) ?_ ?_ pick
  · intro U _ _ empty _ _ _
    exact .inl (fun p _ up => (empty p up).elim)
  intro U V a _ _ _ _ hit _ drop _ ih _ _ choose
  have sub : ∀ p, V p → U p := fun p vp => ((drop p).mp vp).1
  rcases ih (fun p vp => choose p (sub p vp)) with contact|⟨p,q,vp,pq,cop⟩
  · obtain ⟨q,aq⟩ := choose a hit
    obtain ⟨g,gcd⟩ := count_gcd w aq.2.1 hy
    rcases hs_row_cases w g e with ge|ne
    · refine .inr ⟨a,q,hit,aq,?_⟩
      intro c hc cq cy
      obtain ⟨j,hj,cj⟩ := cd_move w (count_greatest w gcd hc cq cy) am_refl ge
      exact (factor_one w hc hj cj).1
    have ng : ¬ SameRow Q g o := by
      obtain ⟨k,_,gk⟩ := gcd.2.1
      obtain ⟨x,i,n,hx,_,_,_,xx,ie,prod'⟩ := aq.2.2
      exact fun go => roc_live w (count_mul w hx hx xx) ie
        ((am_zero w prod').mpr (.inr ((am_zero w gk).mpr (.inl go))))
    obtain ⟨c,hc,cg,_⟩ := op_contact_least w gcd.1 ng ne
    left
    intro p r up pr
    rcases hs_row_cases w a p with ap|diff
    · exact ⟨c,hc,cd_move w (cd_trans w cg gcd.2.1) am_refl (op_nest_same w two ap aq pr),
        cd_trans w cg gcd.2.2.1⟩
    exact contact p r ((drop p).mpr ⟨up,fun pa => diff (am_rev pa)⟩) pr
  exact .inr ⟨p,q,sub p vp,pq,cop⟩

#print axioms OPDivisorContact
#print axioms op_contact_least
#print axioms op_contact_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
