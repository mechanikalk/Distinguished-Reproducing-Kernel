import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m p q d i j : X}

/-- The two primes lie on opposite sides of m, so q divides the
    cofactor r of p. Any further prime, including a repetition,
    would force d² ≤ r and hence n ≤ d²m ≤ rm < rp = n. -/
theorem abc_band_short (w : rw_marked Q e o f M D P)
    (_hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pn : CountDvd Q e o p n) (qn : CountDvd Q e o q n)
    (qm : Within Q e o q m) (mp : Smaller Q e o m p)
    (hd : rc_count Q e o d)
    (floor : ∀ l, CountPrime Q e o l → CountDvd Q e o l n → Within Q e o d l)
    (dd : am_mul Q e o d d i) (im : am_mul Q e o i m j)
    (nj : Within Q e o n j) : am_mul Q e o p q n := by
  obtain ⟨r,hr,pr⟩ := pn
  have nr : ¬ SameRow Q r o := fun ro => nn ((am_zero w pr).mpr (.inr ro))
  have miss : ¬ CountDvd Q e o q p := by
    intro qp
    have pq : Within Q e o p q :=
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (abc_prime_equal w hp hq qp)⟩
    exact read_no_back w mp (within_trans w pq qm)
  obtain ⟨k,hk,qk⟩ := (count_euclid w hq hp.1 hr pr qn).resolve_left miss
  rcases hs_row_cases w k e with ke|ne
  · have rq := am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke
    exact am_move w pr am_refl rq am_refl
  have nk : ¬ SameRow Q k o := fun ko => nr ((am_zero w qk).mpr (.inr ko))
  obtain ⟨l,hl,lk⟩ := count_prime_factor w hk nk ne
  have kr : CountDvd Q e o k r := ⟨q,hq.1,aq_comm w qk (cd_axis w hk)⟩
  have rp := aq_comm w pr (cd_axis w hr)
  have ln := cd_trans w (cd_trans w lk kr) (show CountDvd Q e o r n from ⟨p,hp.1,rp⟩)
  have dk := within_trans w (floor l hl ln) (divisor_within w hl.1 nk lk)
  have ir := abc_mul_mono w hd hk (floor q hq qn) dk dd qk
  obtain ⟨s,_,rm⟩ := cd_mul w hr hm
  have js := abc_mul_mono w (count_mul w hd hd dd) hm ir (abc_within_self w m) im rm
  have sn := (abc_dilate w hm hp.1 hr nr rm rp).mp mp
  exact (read_no_back w sn (within_trans w nj js)).elim

#print axioms abc_band_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
