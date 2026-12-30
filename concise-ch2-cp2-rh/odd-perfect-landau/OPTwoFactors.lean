import OPLargeThird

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

/-- Once a is removed, the only possible prime in the quotient is q.
    Removing q in turn leaves the unit because neither square divides v. -/
theorem op_two_factors (w : rw_marked Q e o f M D P)
    (ha : CountPrime Q e o a) (hq : CountPrime Q e o q)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (all : ∀ p, CountPrime Q e o p → CountDvd Q e o p v → SameRow Q p a ∨ SameRow Q p q)
    (once : ∀ z, am_mul Q e o a a z → ¬ CountDvd Q e o z v)
    (twice : ∀ z, am_mul Q e o q q z → ¬ CountDvd Q e o z v) :
    (CountDvd Q e o v a ∨ CountDvd Q e o q v) ∧
    (∀ x, am_mul Q e o a x v → rc_count Q e o x → CountDvd Q e o q x → SameRow Q x q) := by
  have only : ∀ x, am_mul Q e o a x v → rc_count Q e o x →
      ∀ p, CountPrime Q e o p → CountDvd Q e o p x → SameRow Q p q := by
    intro x ax hx p hp px
    have xv : CountDvd Q e o x v := ⟨a,ha.1,aq_comm w ax (cd_axis w hx)⟩
    apply (all p hp (cd_trans w px xv)).resolve_left
    intro pa
    obtain ⟨k,hk,ak⟩ := cd_move w px pa am_refl
    obtain ⟨z,_,aa⟩ := cd_mul w ha.1 ha.1
    exact once z aa ⟨k,hk,am_compose w aa ak ax⟩
  constructor
  · rcases hs_row_cases w v e with ve|ne
    · exact .inl ⟨a,ha.1,am_move w am_one_left (am_rev ve) am_refl am_refl⟩
    obtain ⟨p,hp,pv⟩ := count_prime_factor w hv nv ne
    rcases all p hp pv with pa|pq
    · obtain ⟨x,hx,ax⟩ := cd_move w pv pa am_refl
      rcases hs_row_cases w x e with xe|nx
      · have va := am_congr w ax (am_one_right w (cd_axis w ha.1)) am_refl xe
        exact .inl (cd_move w (cd_self w hv) am_refl va)
      obtain ⟨r,hr,rx⟩ := count_prime_factor w hx
        (fun xo => nv ((am_zero w ax).mpr (.inr xo))) nx
      have qx := cd_move w rx (only x ax hx r hr rx) am_refl
      exact .inr (cd_trans w qx ⟨a,ha.1,aq_comm w ax (cd_axis w hx)⟩)
    exact .inr (cd_move w pv pq am_refl)
  rintro x ax hx ⟨y,hy,qy⟩
  have nx : ¬ SameRow Q x o := fun xo => nv ((am_zero w ax).mpr (.inr xo))
  have ye : SameRow Q y e := by
    apply (hs_row_cases w y e).resolve_right
    intro ne
    obtain ⟨p,hp,py⟩ := count_prime_factor w hy
      (fun yo => nx ((am_zero w qy).mpr (.inr yo))) ne
    have px : CountDvd Q e o p x := cd_trans w py ⟨q,hq.1,aq_comm w qy (cd_axis w hy)⟩
    obtain ⟨k,hk,qk⟩ := cd_move w py (only x ax hx p hp px) am_refl
    obtain ⟨z,_,qq⟩ := cd_mul w hq.1 hq.1
    have zx : CountDvd Q e o z x := ⟨k,hk,am_compose w qq qk qy⟩
    exact twice z qq (cd_trans w zx ⟨a,ha.1,aq_comm w ax (cd_axis w hx)⟩)
  exact am_congr w qy (am_one_right w (cd_axis w hq.1)) am_refl ye

#print axioms op_two_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
