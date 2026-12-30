import BYLeast
import BYTwo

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The existing two descriptions of the coefficient still agree.
    The support now also excludes every prime factor of the offset. -/
def BYCounts (Q : X → X → Prop) (e o i n q d c : X) : Prop :=
  BQCount Q e o n c q ∧ BXCoefficients Q e o c n q ∧
  ∀ l, CountPrime Q e o l →
    (BQCritical Q e o l c ↔ SameRow Q l n ∨ SameRow Q l q ∨ CountDvd Q e o l d) ∧
    BYPrime Q e o i c l ∧
    (CountDvd Q e o l d → ∀ x y, CountDvd Q e o l x → BXProduct Q e o c x y → SameRow Q y o)

theorem by_counts (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c) :
    BYCounts Q e o i n q d c := by
  have all := fun l (hl : CountPrime Q e o l) => by_prime w hi two en hd cube hl
  have bad := fun l (hl : CountPrime Q e o l) => by_critical w two en hd cube hl
  have rule := by_rule w all
  have three := count_prime_three w two (an_swap w en)
  have hn := (bad n prime).mpr (.inl am_refl)
  have hq := (bad q three).mpr (.inr (.inl am_refl))
  obtain ⟨_,dd,dc⟩ := id cube
  have hc := count_mul w hd (count_mul w hd hd dd) dc
  refine ⟨by_two w two en nn hc,
    ⟨rule,fun _ _ => ⟨fun prod _ ok => by_least w all rule ok prod,
      fun pass => pass _ rule⟩,fun _ => by_exists w all,?_,fun _ _ _ _ _ _ => bx_multiply w⟩,?_⟩
  · intro x y prod
    obtain ⟨hx,nx⟩ := bx_input w prod
    exact ⟨hx,nx,by_box w all prod,fun div =>
      div.elim (bx_blank w prod prime hn) (bx_blank w prod three hq),
      fun _ _ xa => ⟨fun next => by_unique w all (bx_move w prod xa am_refl) next,
        fun yb => bx_move w prod xa yb⟩⟩
  intro l hl
  exact ⟨bad l hl,all l hl,fun ld _ _ lx prod =>
    bx_blank w prod hl ((bad l hl).mpr (.inr (.inr ld))) lx⟩

#print axioms BYCounts
#print axioms by_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
