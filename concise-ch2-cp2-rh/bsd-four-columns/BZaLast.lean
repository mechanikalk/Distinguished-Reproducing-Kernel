import BYzModel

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

/-- The prime at the end of the original count interval.
    Its definition contains no arithmetic reading of the curve. -/
def BZaLast (Q : X → X → Prop) (e o n p : X) : Prop :=
  CountPrime Q e o p ∧ Within Q e o p n ∧
    ∀ q, CountPrime Q e o q → Within Q e o q n → Within Q e o q p

/-- The new endpoint is tested by the count split in bpg_prime.
    If it is composite or a unit, keep the previous greatest prime. -/
theorem bza_last_prime (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (hp : CountPrime Q e o p) (pn : Within Q e o p n) :
    ∃ q, BZaLast Q e o n q := by
  refine rc_induct hn (fun m => Within Q e o p m → ∃ q, BZaLast Q e o m q) ?_ ?_ pn
  · rintro m mo ⟨d,hd,pd⟩
    exact (hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl mo).mp pd)).1).elim
  intro i j hi prev ij pj
  rcases (bpg_prime w).1 j (rc_succ hi ij) (roc_live w hi ij) with prime|miss
  · exact ⟨j,prime,bo_inside w,fun _ _ le => le⟩
  have back : ∀ r, CountPrime Q e o r → Within Q e o r j → Within Q e o r i :=
    fun _ hr rj => bqh_back w ij rj (fun eq => miss (bpg_move w hr eq))
  obtain ⟨q,hq,qi,top⟩ := prev (back p hp pj)
  exact ⟨q,hq,within_trans w qi ⟨e,count_one w,ij⟩,fun r hr rj => top r hr (back r hr rj)⟩

theorem bza_last_unique (w : rw_marked Q e o f M D P)
    (left : BZaLast Q e o n p) (right : BZaLast Q e o n q) : SameRow Q p q :=
  count_bound_antisymm w (right.2.2 p left.1 left.2.1) (left.2.2 q right.1 right.2.1)

/-- A single prime above the exclusion supplies the cutoff.
    Every subsequent greatest prime is too large to divide it. -/
theorem bza_eventually (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →
      (∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p → ¬ CountDvd Q e o p t := by
  obtain ⟨b,hb,d,hd,nd,td⟩ := count_primes_unbounded w ht
  refine ⟨b,hb.1,?_⟩
  intro n hn bn
  refine ⟨bza_last_prime w hn hb bn,?_⟩
  intro p last pt
  have bt := within_trans w (last.2.2 b hb bn) (divisor_within w last.1.1 nt pt)
  have tb := count_bound_antisymm w ⟨d,hd,td⟩ bt
  exact nd ((an_group w).cancel td ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2
    (am_rev tb))

#print axioms BZaLast
#print axioms bza_last_prime
#print axioms bza_last_unique
#print axioms bza_eventually
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
