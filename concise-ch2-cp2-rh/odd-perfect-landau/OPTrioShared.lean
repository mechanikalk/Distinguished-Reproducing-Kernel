import OPTrioSimple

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


variable {S B : X → Prop}

/-- A common prime of M and a marked cofactor must be its
    least prime. A different mark cannot supply the same row. -/
theorem op_trio_shared (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B h m)
    (all : ∀ a, B a → OPContactFactor Q e o d b S a)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (low : ∀ a, B a → Within Q e o c a)
    (sp : S p) (pq : OPNestRead Q e o d b p q)
    (hr : CountPrime Q e o r) (rq : CountDvd Q e o r q) (rm : CountDvd Q e o r m) :
    Within Q e o c r ∧ ∀ i, CountPrime Q e o i → CountDvd Q e o i q → Within Q e o r i := by
  obtain ⟨a,ba,ar⟩ := (op_trio_simple w prod (fun i t => (all i t).1) hr rm).1
  obtain ⟨_,y,z,sy,yz,az,least⟩ := all a ba
  have py := (hs_row_cases w p y).resolve_right (fun diff =>
    hr.2.2.1 (apart p y q z sp sy pq yz diff r hr.1 rq (cd_move w az ar am_refl)))
  have qz := op_nest_same w two py pq yz
  obtain ⟨j,hj,cj⟩ := low a ba
  refine ⟨⟨j,hj,(ag_rows w am_refl am_refl ar).mp cj⟩,?_⟩
  intro i hi iq
  obtain ⟨g,hg,ag⟩ := least i hi (cd_move w iq am_refl qz)
  exact ⟨g,hg,(ag_rows w ar am_refl am_refl).mp ag⟩

/-- A prime in every one of the three norms but outside M must
    lie strictly below the least selected prime. It therefore
    misses every marked cofactor, even those with many primes. -/
theorem op_trio_select (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B h m)
    (all : ∀ a, B a → OPContactFactor Q e o d b S a)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (low : ∀ a, B a → Within Q e o c a)
    (sp : S p) (pq : OPNestRead Q e o d b p q)
    (hr : CountPrime Q e o r) (rq : CountDvd Q e o r q) (rm : CountDvd Q e o r m)
    (small : ∀ i, CountPrime Q e o i → (¬ CountDvd Q e o i m) → CountDvd Q e o i a →
      CountDvd Q e o i j → CountDvd Q e o i k → Smaller Q e o i c)
    (hi : CountPrime Q e o i) (iq : CountDvd Q e o i q)
    (ia : CountDvd Q e o i a) (ij : CountDvd Q e o i j) (ik : CountDvd Q e o i k) :
    SameRow Q i r := by
  have first := op_trio_shared w two prod all apart low sp pq hr rq rm
  have ri := first.2 i hi iq
  have im := (cd_decide w hi.1 (op_row_counts w prod).2).resolve_right (fun miss =>
    read_no_back w (small i hi miss ia ij ik) (within_trans w first.1 ri))
  exact count_bound_antisymm w ((op_trio_shared w two prod all apart low sp pq hi iq im).2 r hr rq) ri

#print axioms op_trio_shared
#print axioms op_trio_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
