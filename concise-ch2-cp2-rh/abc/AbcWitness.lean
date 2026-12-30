import AbcCap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k n : X}

/-- Each prime step increments one multiplicity. If the old bound
    holds, inspect the gap at that prime. A zero gap produces a witness
    and a positive gap absorbs the increment. An earlier witness survives. -/
theorem abc_cap_cases (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k) :
    AbcCap Q e o n k ∨ ∃ p j, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧
      Smaller Q e o k j := by
  refine count_prime_induction w hn nn (fun x => AbcCap Q e o x k ∨
    ∃ p j, CountPrime Q e o p ∧ CountMultiplicity Q e o p x j ∧ Smaller Q e o k j) ?_ ?_
  · intro a ae
    left
    intro p j _ tj
    exact ⟨k,hk,an_swap w ((rc_add_zero w (tally_unit w tj ae)).mpr am_refl)⟩
  intro p a b hp ha na ih pa
  have plus := (an_group w).reversible.toProbeSum.total
  rcases ih with cap|⟨q,j,hq,tj,r,hr,nr,kr⟩
  · obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) ha na
    obtain ⟨r,hr,jr⟩ := cap p j hp tj
    obtain ⟨l,je⟩ := plus j e
    have hit : PrimeHit Q e o p p e := .inl ⟨am_refl,am_refl⟩
    have tl := tally_push w hp hit tj pa je
    rcases rc_cases hr with ro|⟨s,hs,se⟩
    · have jk := (rc_add_zero w ro).mp jr
      exact .inr ⟨p,l,hp,tl,e,count_one w,am_one_live w,(ag_rows w jk am_refl am_refl).mp je⟩
    have ls := an_swap w (az_rotate w se (an_swap w je) (an_swap w jr))
    left
    intro q t hq tt
    rcases hs_row_cases w p q with pq|np
    · have lt := tally_unique w (hit_weight w q) (multiplicity_move w tl pq) tt
      exact ⟨s,hs,(ag_rows w lt am_refl am_refl).mp ls⟩
    obtain ⟨u,v,tu,uvHit,uv⟩ := tally_strip w (hit_weight w q) tt hp ha pa
    have vo := (uvHit.resolve_left (fun h => np h.1)).2
    obtain ⟨g,hg,ug⟩ := cap q u hq tu
    exact ⟨g,hg,(ag_rows w ((rc_add_zero w vo).mp uv) am_refl am_refl).mp ug⟩
  obtain ⟨s,hs,hit,_⟩ := hit_weight w q p hp
  obtain ⟨l,js⟩ := plus j s
  obtain ⟨g,rs⟩ := plus r s
  have ng : ¬ SameRow Q g o := fun go => nr
    (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hs)
      ((ag_rows w am_refl am_refl go).mp rs)).1
  exact .inr ⟨q,l,hq,tally_push w hp hit tj pa js,g,count_add w hr hs rs,ng,az_rotate w kr rs js⟩

theorem abc_over_cap (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (bad : ¬ AbcCap Q e o n k) :
    ∃ p j, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧ Smaller Q e o k j :=
  (abc_cap_cases w hn nn hk).resolve_left bad

#print axioms abc_cap_cases
#print axioms abc_over_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
