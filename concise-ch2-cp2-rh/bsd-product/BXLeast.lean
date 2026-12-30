import BXUnique
import BXRule

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c i n q x y : X}

/-- Peel one prime at a time. A repeated prime uses both preceding
    indices. Uniqueness for the product identifies the exact row to
    pass to the competing rule, which need not respect changes of names. -/
theorem bx_least (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → BQPrime Q e o i n q c p)
    (rule : BXRule Q e o c (BXProduct Q e o c)) {F : X → X → Prop}
    (ok : BXRule Q e o c F) (prod : BXProduct Q e o c x y) : F x y := by
  refine row_count_descent w (fun b => ∀ t, BXProduct Q e o c b t → F b t)
    ?_ (bx_input w prod).1 y prod
  intro b hb ih t bt
  rcases hs_row_cases w b e with be|ne
  · exact ok.1 b t be (bx_unique w all bt (bx_start be am_refl))
  have nb := (bx_input w bt).2
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hb nb ne
  have na := fun ao => nb ((am_zero w pa).mpr (.inr ao))
  have ab := cd_drop w ha hp.1 nb (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  obtain ⟨u,au⟩ := bx_exists w all ha na
  have fu := ih a ha ab u au
  obtain ⟨critical,_,R,N,_,T,_,_,count,hN,_,_,ep,_,NT,_⟩ := all p hp
  have bad : BQCritical Q e o p c → F b t := fun hit =>
    (ok.2 p hp).1 hit a u b t fu pa
      (bx_unique w all bt ((rule.2 p hp).1 hit a u b o au pa am_refl))
  rcases hs_row_cases w p n with pn|np
  · exact bad (critical.mpr (.inl pn))
  rcases hs_row_cases w p q with pq|nq
  · exact bad (critical.mpr (.inr pq))
  have good : ¬ BQCritical Q e o p c := fun hit => nq ((critical.mp hit).resolve_left np)
  have first := (rule.2 p hp).2 good N R T count ep NT
  have second := (ok.2 p hp).2 good N R T count ep NT
  have rp := cd_axis w hp.1
  have rT := az_diff_axis w (cd_axis w hN) (an_sum_axis w am_unit rp ep) NT
  obtain ⟨s,Tu,_⟩ := am_total w rT u
  rcases cd_decide w hp.1 ha with ⟨m,hm,pm⟩|miss
  · have nm := fun mo => na ((am_zero w pm).mpr (.inr mo))
    have ma := divisor_within w hm na ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
    obtain ⟨v,mv⟩ := bx_exists w all hm nm
    have fv := ih m hm (bh_then w ma ab) v mv
    obtain ⟨r,pv,_⟩ := am_total w rp v
    obtain ⟨l,rl⟩ := (an_group w).reversible.onto r s
    have lr := an_swap w rl
    have lt := bx_unique w all (first.2 m v a u b r s l mv au pm pa pv Tu lr) bt
    exact second.2 m v a u b r s t fv fu pm pa pv Tu ((ag_rows w lt am_refl am_refl).mp lr)
  have st := bx_unique w all (first.1 a u b s au pa miss Tu) bt
  exact second.1 a u b t fu pa miss (am_move w Tu am_refl am_refl st)

#print axioms bx_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
