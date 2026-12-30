import BZbBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Strip one of the motions recorded by the length tally. -/
theorem bzb_peel (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i)
    (ij : IntrinsicSum Q i e j) (len : CountLength Q e o t j) :
    ∃ p a, CountPrime Q e o p ∧ CountLength Q e o a i ∧ am_mul Q e o p a t := by
  obtain ⟨ht,nt⟩ := tally_input w len
  have ne : ¬ SameRow Q t e := fun te => roc_live w hi ij (tally_unit w len te)
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w ht nt ne
  obtain ⟨n,k,tn,ke,nk⟩ := tally_strip w (length_weight w) len hp ha pa
  have ni := rc_injective w ((ag_rows w am_refl ke am_refl).mp nk) ij am_refl
  exact ⟨p,a,hp,tally_move w tn am_refl ni,pa⟩

theorem bzb_length_zero (w : rw_marked Q e o f M D P) (jo : SameRow Q j o)
    (len : CountLength Q e o t j) : SameRow Q t e := by
  obtain ⟨ht,nt⟩ := tally_input w len
  refine (hs_row_cases w t e).resolve_right ?_
  intro ne
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w ht nt ne
  obtain ⟨i,k,prev,ke,ik⟩ := tally_strip w (length_weight w) len hp ha pa
  exact roc_live w (tally_output w (length_weight w) prev)
    ((ag_rows w am_refl ke am_refl).mp ik) jo

/-- Keep each earlier cutoff valid when the interval gains a prime. -/
theorem bzb_finite (w : rw_marked Q e o f M D P) (hN : rc_count Q e o N)
    (test : ∀ p, CountPrime Q e o p → ∃ a, rc_count Q e o a ∧
      ∀ q b, CountPrime Q e o q → SameRow Q p q → Within Q e o a b → R q b) :
    ∃ b, rc_count Q e o b ∧ ∀ p, CountPrime Q e o p → Within Q e o p N → R p b := by
  suffices ∃ a, rc_count Q e o a ∧
      ∀ p b, CountPrime Q e o p → Within Q e o p N → Within Q e o a b → R p b by
    obtain ⟨a,ha,late⟩ := this
    exact ⟨a,ha,fun p hp pn => late p a hp pn (bo_inside w)⟩
  refine rc_induct hN (fun n => ∃ a, rc_count Q e o a ∧
    ∀ p b, CountPrime Q e o p → Within Q e o p n → Within Q e o a b → R p b) ?_ ?_
  · intro n no
    refine ⟨o,rc_null am_refl,?_⟩
    rintro p b hp ⟨d,hd,pd⟩ _
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl no).mp pd)).1).elim
  rintro i j hi ⟨a,ha,prev⟩ ij
  rcases (bpg_prime w).1 j (rc_succ hi ij) (roc_live w hi ij) with prime|miss
  · obtain ⟨c,hc,next⟩ := test j prime
    obtain ⟨d,ac⟩ := (an_group w).reversible.toProbeSum.total a c
    refine ⟨d,count_add w ha hc ac,?_⟩
    intro p b hp pj db
    rcases hs_row_cases w p j with eq|ne
    · exact next p b hp (am_rev eq) (within_trans w ⟨a,ha,an_swap w ac⟩ db)
    exact prev p b hp (bqh_back w ij pj ne) (within_trans w ⟨c,hc,ac⟩ db)
  exact ⟨a,ha,fun p b hp pj => prev p b hp (bqh_back w ij pj (fun eq => miss (bpg_move w hp eq)))⟩

#print axioms bzb_peel
#print axioms bzb_length_zero
#print axioms bzb_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
