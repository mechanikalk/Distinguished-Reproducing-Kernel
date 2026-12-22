import OPTrioLeast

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


/-- For a product of distinct primes a prime divisor comes
    from exactly one row. Removing that row loses the prime. -/
theorem op_trio_simple {B : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o B h m) (all : ∀ r, B r → CountPrime Q e o r)
    (hr : CountPrime Q e o r) (rm : CountDvd Q e o r m) :
    (∃ a, B a ∧ SameRow Q a r) ∧ ∀ u, am_mul Q e o r r u → ¬ CountDvd Q e o u m := by
  obtain ⟨a,ba,ar⟩ := (op_nest_threshold_seen w prod r).resolve_right
    (fun miss => op_crowd_miss w prod hr (fun q bq => ⟨all q bq,miss q bq⟩) rm)
  refine ⟨⟨a,ba,ar⟩,?_⟩
  intro u rr um
  obtain ⟨R,l,y,drop,rest,_,ay⟩ := op_row_strip w prod ba (all a ba).1
  have no := op_crowd_miss w rest (all a ba) (fun q rq =>
    ⟨all q ((drop q).mp rq).1,((drop q).mp rq).2⟩)
  exact no (op_unscale w (all a ba).2.1 (all a ba).1
    (am_move w rr (am_rev ar) (am_rev ar) am_refl) ay um)

/-- Intersect four divisor readings. A single common prime
    with no repeated copy accounts for every nonunit divisor. -/
theorem op_trio_divisor (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (nq : ¬ SameRow Q q o)
    (rq : CountDvd Q e o r q) (ra : CountDvd Q e o r a)
    (rb : CountDvd Q e o r b) (rc : CountDvd Q e o r c)
    (only : ∀ p, CountPrime Q e o p → CountDvd Q e o p q → CountDvd Q e o p a →
      CountDvd Q e o p b → CountDvd Q e o p c → SameRow Q p r)
    (once : ∀ v, am_mul Q e o r r v → CountDvd Q e o v a → CountDvd Q e o v c → False)
    (hu : rc_count Q e o u) :
    (CountDvd Q e o u q ∧ CountDvd Q e o u a ∧ CountDvd Q e o u b ∧ CountDvd Q e o u c) ↔
      CountDvd Q e o u r := by
  refine ⟨?_,fun ur => ⟨cd_trans w ur rq,cd_trans w ur ra,cd_trans w ur rb,cd_trans w ur rc⟩⟩
  rintro ⟨uq,ua,ub,uc⟩
  have nu : ¬ SameRow Q u o := by
    intro uo
    obtain ⟨s,_,us⟩ := uq
    exact nq ((am_zero w us).mpr (.inl uo))
  have single : ∀ p, CountPrime Q e o p → CountDvd Q e o p u → SameRow Q p r :=
    fun p hp pu => only p hp (cd_trans w pu uq) (cd_trans w pu ua)
      (cd_trans w pu ub) (cd_trans w pu uc)
  rcases hs_row_cases w u e with ue|ne
  · exact ⟨r,hr.1,am_move w am_one_left (am_rev ue) am_refl am_refl⟩
  obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
  obtain ⟨t,ht,rt⟩ := cd_move w pu (single p hp pu) am_refl
  rcases hs_row_cases w t e with te|nt
  · exact cd_move w (cd_self w hr.1)
      (am_rev (am_congr w rt (am_one_right w (cd_axis w hr.1)) am_refl te)) am_refl
  have live : ¬ SameRow Q t o := fun to' => nu ((am_zero w rt).mpr (.inr to'))
  obtain ⟨s,hs,st⟩ := count_prime_factor w ht live nt
  have su := cd_trans w st ⟨r,hr.1,aq_comm w rt (cd_axis w ht)⟩
  obtain ⟨v,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨l,hl,rl⟩ := cd_move w st (single s hs su) am_refl
  have vu : CountDvd Q e o v u := ⟨l,hl,am_compose w rr rl rt⟩
  exact (once v rr (cd_trans w vu ua) (cd_trans w vu uc)).elim

#print axioms op_trio_simple
#print axioms op_trio_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
