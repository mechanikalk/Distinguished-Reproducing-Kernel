import BGbBase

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

/-- The same bounded interval is fixed before taking primes.
    Both the prime and the proposed count may vary with t. -/
def BGbRange (Q : X → X → Prop) (e o A B h n r i j m a b : X) (G : X → X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ∃ p k, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
    BCeWide Q e o r p ∧ Smaller Q e o t p ∧ rc_count Q e o k ∧
    Within Q e o a k ∧ Within Q e o k b ∧ BGbAt Q e o A B i j m k p (BCeGate Q e o n r) G

theorem bgb_select (w : rw_marked Q e o f M D P)
    (tail : ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧ C p)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hq : rc_count Q e o q) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p g ∧ Smaller Q e o q p ∧ C p := by
  obtain ⟨t,gq⟩ := (an_group w).reversible.toProbeSum.total g q
  obtain ⟨p,hp,tp,obs⟩ := tail t (count_add w hg hq gq)
  refine ⟨p,hp,?_,?_,obs⟩
  · exact fun pg => read_no_back w tp (within_trans w (divisor_within w hp.1 ng pg) ⟨q,hq,gq⟩)
  · exact (bds_bound w (.inl hp.1) hq).resolve_right (fun pq =>
      read_no_back w tp (within_trans w pq ⟨g,hg,an_swap w gq⟩))

#print axioms BGbRange
#print axioms bgb_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
