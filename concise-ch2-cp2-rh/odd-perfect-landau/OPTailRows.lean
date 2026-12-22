import OPTailFew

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

/-- Reading all prime divisors by removing a full power at
    each step gives a row product of exactly those divisors. -/
theorem op_tail_rows (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) :
    ∃ i y, OPRowProduct Q e o (fun p => CountPrime Q e o p ∧ CountDvd Q e o p n) i y := by
  refine row_count_descent w (fun x => ∀ c s, DivisorRead Q e o x c s →
    ∃ i y, OPRowProduct Q e o (fun p => CountPrime Q e o p ∧ CountDvd Q e o p x) i y)
    ?_ (count_read_counts w read.2).1 c s read
  intro x hx ih i r scan
  rcases hs_row_cases w x e with xe|ne
  · refine ⟨o,e,?_⟩
    intro R start _
    refine start _ _ _ ?_ am_refl am_refl
    rintro p ⟨hp,px⟩
    obtain ⟨v,hv,pv⟩ := cd_move w px am_refl xe
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx scan.1 ne
  obtain ⟨k,a,m,h,b,j,u,_,pow,am,free,power,base,_⟩ := op_split_read w hp scan
  have ha := (count_read_counts w power.2).1
  have hm := (count_read_counts w base.2).1
  have ma := aq_comm w am (cd_axis w hm)
  have nae : ¬ SameRow Q a e := fun ae =>
    free (cd_move w px am_refl (am_congr w am am_one_left ae am_refl))
  obtain ⟨l,y,prod⟩ := ih m hm (cd_drop w hm ha scan.1 ma nae) j u base
  obtain ⟨z,_,py⟩ := cd_mul w hp.1 (op_row_counts w prod).2
  obtain ⟨v,lv⟩ := (an_group w).reversible.toProbeSum.total l e
  refine ⟨v,z,op_row_push hp.1 ⟨hp,px⟩ ?_ prod lv py⟩
  intro q
  constructor
  · rintro ⟨hq,qm⟩
    exact ⟨⟨hq,cd_trans w qm ⟨a,ha,ma⟩⟩,fun qp => free (cd_move w qm qp am_refl)⟩
  rintro ⟨⟨hq,qx⟩,diff⟩
  have miss := (multiplicity_power w hp pow q).2 (fun pq => diff (am_rev pq))
  exact ⟨hq,(count_euclid w hq ha hm am qx).resolve_left
    (fun qa => (multiplicity_support w hq miss).mp qa am_refl)⟩

#print axioms op_tail_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
