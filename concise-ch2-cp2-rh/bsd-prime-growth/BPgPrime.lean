import BHqReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Keep only primes outside the finite set of divisors of t. -/
def BPgPrime (Q : X → X → Prop) (e o t p : X) : Prop :=
  CountPrime Q e o p ∧ ¬ CountDvd Q e o p t

/-- The unit gained by a divisor pass on these rows. -/
def BPgUnit (Q : X → X → Prop) (e o t : X) : X → X → Prop :=
  BFsKeep Q o (BPgPrime Q e o t) (BAOnes Q e)

theorem bpg_move (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pq : SameRow Q p q) : CountPrime Q e o q :=
  ⟨count_move w hp.1 pq,fun qo => hp.2.1 (am_trans pq qo),
    fun qe => hp.2.2.1 (am_trans pq qe),fun i j hi hj ij =>
      hp.2.2.2 i j hi hj (am_move w ij am_refl am_refl (am_rev pq))⟩

theorem bpg_prime (w : rw_marked Q e o f M D P) :
    BFsTest Q e o (CountPrime Q e o) := by
  refine ⟨?_,fun _ _ _ _ pq => ⟨fun hp => bpg_move w hp pq,
    fun hq => bpg_move w hq (am_rev pq)⟩⟩
  intro p hp np
  rcases hs_row_cases w p e with pe|ne
  · exact .inr (fun prime => prime.2.2.1 pe)
  rcases count_split w hp np ne with prime|⟨a,b,ha,hb,ab,na,nb⟩
  · exact .inl prime
  exact .inr (fun prime => (prime.2.2.2 a b ha hb ab).elim na nb)


theorem bpg_test (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BFsTest Q e o (BPgPrime Q e o t) := by
  refine ⟨?_,?_⟩
  · intro p hp np
    rcases (bpg_prime w).1 p hp np with pp|no
    · rcases cd_decide w hp ht with pt|nt
      · exact .inr (fun hit => hit.2 pt)
      exact .inl ⟨pp,nt⟩
    exact .inr (fun hit => no hit.1)
  intro p q _ _ pq
  exact ⟨fun hit => ⟨bpg_move w hit.1 pq,fun qt => hit.2 (cd_move w qt (am_rev pq) am_refl)⟩,
    fun hit => ⟨bpg_move w hit.1 (am_rev pq),fun pt => hit.2 (cd_move w pt pq am_refl)⟩⟩

theorem bpg_unit (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BOData Q e o (BPgUnit Q e o t) :=
  bfs_keep w (ba_ones w) (bpg_test w ht)

theorem bpg_pos (w : rw_marked Q e o f M D P) {C : X → Prop} (n x : X)
    (_ : rc_count Q e o n) (_ : ¬ SameRow Q n o)
    (read : BFsKeep Q o C (BAOnes Q e) n x) : rc_count Q e o x :=
  read.elim (fun hit => count_move w (count_one w) (am_rev hit.2)) (fun miss => rc_null miss.2)

#print axioms BPgPrime
#print axioms BPgUnit
#print axioms bpg_move
#print axioms bpg_prime
#print axioms bpg_test
#print axioms bpg_unit
#print axioms bpg_pos
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
