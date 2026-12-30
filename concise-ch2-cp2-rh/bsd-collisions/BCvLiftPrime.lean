import BCvBase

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

/-- Failure to avoid a positive support has an actual common prime.
    Inspect the divisibility of the input at each prime step. -/
theorem bcv_lift_prime (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (hit : ¬ BSpAvoid Q e o t n) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p t ∧ CountDvd Q e o p n := by
  refine count_prime_induction w ht nt (fun a => ¬ BSpAvoid Q e o a n →
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p a ∧ CountDvd Q e o p n) ?_ ?_ hit
  · intro a ae no
    exact (no (fun p hp pn pa => bsp_avoid_unit w n p hp pn (cd_move w pa am_refl ae))).elim
  intro p a b hp ha _ prev pa no
  rcases cd_decide w hp.1 hn with pn|miss
  · exact ⟨p,hp,⟨a,ha,pa⟩,pn⟩
  obtain ⟨q,hq,qa,qn⟩ := prev (fun good => no ((bsp_avoid_more w hp ha pa n).mpr ⟨good,miss⟩))
  exact ⟨q,hq,cd_trans w qa ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩,qn⟩

/-- Removing the whole power of the new prime retains every old hit.
    A different prime cannot divide the removed power. -/
theorem bcv_lift_retain (w : rw_marked Q e o f M D P)
    (avoid : BSpAvoid Q e o h t) (pt : CountDvd Q e o p t)
    (block : BXBlock Q e o p i m q n) :
    ∀ a, CountPrime Q e o a → CountDvd Q e o a n → CountDvd Q e o a h →
      CountDvd Q e o a q := by
  have hm := (bx_block_info w block).1
  obtain ⟨hp,_,power,hq,_,mq⟩ := block
  intro a ha an' ah
  have ne : ¬ SameRow Q p a := fun eq => avoid a ha (cd_move w pt eq am_refl) ah
  exact (count_euclid w ha hm hq mq an').resolve_left (fun hit =>
    (multiplicity_support w ha ((multiplicity_power w hp power a).2 ne)).mp hit am_refl)

#print axioms bcv_lift_prime
#print axioms bcv_lift_retain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
