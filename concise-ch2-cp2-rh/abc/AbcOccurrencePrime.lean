import AbcOccurrenceFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r h p j : X}

/-- A common divisor of the multiplicities of all primes present in n. -/
def AbcOccurrenceCommon (Q : X → X → Prop) (e o n p : X) : Prop :=
  ∀ q k, CountPrime Q e o q → CountDvd Q e o q n →
    CountMultiplicity Q e o q n k → CountDvd Q e o p k

/-- If p occurs in n, only the term for p loses its copy of p from
    the radical. If p is absent, every term must supply p through
    its multiplicity. -/
theorem abc_occurrence_prime (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (factor : AbcOccurrenceFactor Q e o n r h)
    (hp : CountPrime Q e o p) (pj : CountMultiplicity Q e o p n j) :
    (CountDvd Q e o p n → (CountDvd Q e o p h ↔ CountDvd Q e o p j)) ∧
    ((¬ CountDvd Q e o p n) → (CountDvd Q e o p h ↔ AbcOccurrenceCommon Q e o n p)) := by
  have rn := (rad.2 n hn).mpr (fun _ _ _ _ qn => qn)
  have present {q : X} (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) :
      CountDvd Q e o q r :=
    (rad.2 r rad.1).mp (cd_self w rad.1) q hq.1 hq.2.1
      ((count_image_prime w hq.1 hq.2.1).mp hq) qn
  have test := factor.2 p hp.1
  have read {q k x : X} (ph : CountDvd Q e o p h) (hq : CountPrime Q e o q)
      (qk : CountMultiplicity Q e o q n k) (hx : rc_count Q e o x)
      (qx : am_mul Q e o q x r) : CountDvd Q e o p k ∨ CountDvd Q e o p x := by
    have hk := tally_output w (hit_weight w q) qk
    obtain ⟨y,_,kx⟩ := cd_mul w hk hx
    exact count_euclid w hp hk hx kx (test.mp ph q k x y hq qk hx qx kx)
  constructor
  · intro pn
    have pr := present hp pn
    constructor
    · intro ph
      obtain ⟨x,hx,px⟩ := pr
      have nr := ((abc_radical_iff w hn nn).mp rad).2.1
      have nx : ¬ SameRow Q x o := fun xo => nr ((am_zero w px).mpr (.inr xo))
      exact (read ph hp pj hx px).resolve_right
        (abc_single_strip w hp hx nx px (abc_radical_single w hn nn rad)).2
    intro div
    refine test.mpr ?_
    intro q k x y hq qk hx qx kx
    rcases count_euclid w hp hq.1 hx qx pr with pq|px
    · have qp := abc_prime_equal w hq hp pq
      have jk := tally_unique w (hit_weight w q) (multiplicity_move w pj (am_rev qp)) qk
      exact cd_trans w (cd_move w div am_refl jk) ⟨x,hx,kx⟩
    exact cd_trans w px ⟨k,tally_output w (hit_weight w q) qk,aq_comm w kx (cd_axis w hx)⟩
  intro miss
  constructor
  · intro ph q k hq qn qk
    obtain ⟨x,hx,qx⟩ := present hq qn
    have xn := cd_trans w (show CountDvd Q e o x r from ⟨q,hq.1,aq_comm w qx (cd_axis w hx)⟩) rn
    exact (read ph hq qk hx qx).resolve_right (fun px => miss (cd_trans w px xn))
  intro common
  refine test.mpr ?_
  intro q k x y hq qk hx qx kx
  have qn := cd_trans w (show CountDvd Q e o q r from ⟨x,hx,qx⟩) rn
  exact cd_trans w (common q k hq qn qk) ⟨x,hx,kx⟩

#print axioms AbcOccurrenceCommon
#print axioms abc_occurrence_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
