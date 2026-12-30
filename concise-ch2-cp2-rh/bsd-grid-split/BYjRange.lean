import BYjCut
import BYjBound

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The same count k works before choosing the precision. The
    cutoff can be arbitrarily far below n and above any fixed count.
    The estimate applies to every fitting cutoff, taking absolute
    values of the grouped contributions before summing. -/
def BYjRange (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m →
    (∀ l, rc_count Q e o l → ¬ SameRow Q l o →
      ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →
        ∃ r u, BYjCut Q e o k m n r ∧ Within Q e o l r ∧ am_mul Q e o l r u ∧ Within Q e o u n) ∧
    ∀ n r v x s, rc_count Q e o n → BYjCut Q e o k m n r →
      BOScan Q e o (BSmSize Q e o (BLAt Q e o G
        (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v →
      am_mul Q e o m v x → am_mul Q e o n n s → Box Q e o x s

theorem byj_range (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G) :
    BYjRange Q e o k G := by
  intro m hm
  refine ⟨fun _ => byj_choose w hk hm,?_⟩
  rintro n r v x s hn ⟨hr,nr,z,j,a,d,g,rr,_,mk,tally,ja,nd,gz⟩ abs mv nn
  exact byj_bound w data hk linear hm mk hr nr rr hn nn tally ja nd gz abs mv

#print axioms BYjRange
#print axioms byj_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
