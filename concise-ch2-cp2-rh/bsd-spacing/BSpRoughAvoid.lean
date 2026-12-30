import BSpCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p d n t u x y : X}

/-- No prime observed at n occurs in the multiplier t. -/
def BSpAvoid (Q : X → X → Prop) (e o t n : X) : Prop :=
  ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p t

theorem bsp_avoid_move (w : rw_marked Q e o f M D P) (xy : SameRow Q x y) :
    BSpAvoid Q e o t x ↔ BSpAvoid Q e o t y :=
  ⟨fun h p hp py => h p hp (cd_move w py am_refl (am_rev xy)),
    fun h p hp px => h p hp (cd_move w px am_refl xy)⟩

theorem bsp_avoid_unit (w : rw_marked Q e o f M D P) (n : X) :
    BSpAvoid Q e o e n := by
  rintro p hp _ ⟨a,ha,pa⟩
  exact hp.2.2.1 (factor_one w hp.1 ha pa).1

theorem bsp_avoid_more (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t)
    (pt : am_mul Q e o p t u) (n : X) :
    BSpAvoid Q e o u n ↔ BSpAvoid Q e o t n ∧ ¬ CountDvd Q e o p n := by
  constructor
  · intro h
    exact ⟨fun q hq qn qt => h q hq qn
      (cd_trans w qt ⟨p,hp.1,aq_comm w pt (cd_axis w ht)⟩),
      fun pn => h p hp pn ⟨t,ht,pt⟩⟩
  rintro ⟨old,miss⟩ q hq qn qu
  rcases count_euclid w hq hp.1 ht pt qu with qp|qt
  · exact miss (cd_move w qn (bhc_prime w hq hp qp) am_refl)
  exact old q hq qn qt

theorem bsp_avoid_mul (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d)
    (pd : am_mul Q e o p d n) (miss : ¬ CountDvd Q e o p t) :
    BSpAvoid Q e o t n ↔ BSpAvoid Q e o t d := by
  have test := bsp_avoid_more w hp hd pd t
  constructor
  · intro h q hq qd qt
    exact (test.mp (fun a ha at' an' => h a ha an' at')).1 q hq qt qd
  intro h q hq qn qt
  exact test.mpr ⟨fun a ha at' ad => h a ha ad at',miss⟩ q hq qt qn

/-- Each prime factor of the multiplier introduces one decidable
    divisor test on the input. -/
theorem bsp_avoid_cases (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n) :
    BSpAvoid Q e o t n ∨ ¬ BSpAvoid Q e o t n := by
  refine count_prime_induction w ht nt
    (fun a => BSpAvoid Q e o a n ∨ ¬ BSpAvoid Q e o a n) ?_ ?_
  · intro a ae
    exact .inl (fun p hp pn pa => bsp_avoid_unit w n p hp pn (cd_move w pa am_refl ae))
  intro p a b hp ha _ old pa
  have test := bsp_avoid_more w hp ha pa n
  rcases old with keep|no
  · rcases cd_decide w hp.1 hn with yes|miss
    · exact .inr (fun h => (test.mp h).2 yes)
    exact .inl (test.mpr ⟨keep,miss⟩)
  exact .inr (fun h => no (test.mp h).1)

#print axioms BSpAvoid
#print axioms bsp_avoid_move
#print axioms bsp_avoid_unit
#print axioms bsp_avoid_more
#print axioms bsp_avoid_mul
#print axioms bsp_avoid_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
