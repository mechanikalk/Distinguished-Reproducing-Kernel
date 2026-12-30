import BPoFirst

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Require every failed recovery in the freedom test to be
    witnessed by an abscissa with even denominator. -/
def BPoWitness (Q : X → X → Prop) (e o A B n : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∃ z, BPoAt Q e o n n z ∧ BUSpan Q e o A B C y z ∧
      ¬ C z ∧ ¬ BUSpan Q e o A B C z y

theorem bpo_witness (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (old : BUClosed Q e o A B C)
    (pt : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ BPoWitness Q e o A B n C x := by
  constructor
  · intro free
    refine ⟨free.1,?_⟩
    intro y xy miss
    obtain ⟨u,yu,outside,no⟩ := free.2 y xy miss
    have xu := bu_nested xy yu
    obtain ⟨z,pole,uz,new⟩ := bpo_span w two prime hA hB mask nh old
      ((bu_span w old pt).1 u xu) (bu_replace free xu outside)
    exact ⟨z,pole.2,bu_nested yu uz,new.1,fun zy => no (bu_nested uz zy)⟩
  rintro ⟨miss,each⟩
  refine ⟨miss,?_⟩
  intro y xy outside
  obtain ⟨z,_,rest⟩ := each y xy outside
  exact ⟨z,rest⟩

/-- At the *last* step both the chosen generator and each witness
    can be required to have the denominator property. -/
theorem bpo_relative (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) :
    BUAdvance Q e o A B i ↔
      ∃ C z, BUChain Q e o A B i C ∧ BPoFamily Q e o A B n n z ∧
        BPoWitness Q e o A B n C z := by
  constructor
  · rintro ⟨C,x,chain,pt,interval⟩
    have old := (bu_closed w chain).2
    obtain ⟨z,hit,_,new⟩ := bpo_span w two prime hA hB mask nh old pt
      ((bu_interval w old pt).mpr interval)
    exact ⟨C,z,chain,hit,(bpo_witness w two prime hA hB mask nh old hit.1).mp new⟩
  rintro ⟨C,z,chain,hit,new⟩
  have old := (bu_closed w chain).2
  exact ⟨C,z,chain,hit.1,(bu_interval w old hit.1).mp
    ((bpo_witness w two prime hA hB mask nh old hit.1).mpr new)⟩

#print axioms BPoWitness
#print axioms bpo_witness
#print axioms bpo_relative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
