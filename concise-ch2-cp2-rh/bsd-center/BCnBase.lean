import BGrReturn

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

/-- Count the same spacing inside one further running sum. -/
def BCnL (Q : X → X → Prop) (e o n d v : X) : Prop :=
  BOScan Q e o (BOTotal Q e o (BKStride Q e o (BAOnes Q e) d)) o n v

/-- The unspaced triangle and its running sum. -/
def BCnT (Q : X → X → Prop) (e o n t : X) : Prop :=
  BOTotal Q e o (BAOnes Q e) n t

def BCnC (Q : X → X → Prop) (e o n t : X) : Prop :=
  BOScan Q e o (BCnT Q e o) o n t

/-- V(n) = T_d(n) - T_c(n+1) where c=d+2. -/
def BCnV (Q : X → X → Prop) (e o d c n v : X) : Prop :=
  ∃ j x y, IntrinsicSum Q n e j ∧ BKAt Q e o (BAOnes Q e) n d x ∧
    BKAt Q e o (BAOnes Q e) j c y ∧ IntrinsicSum Q y v x

/-- The second difference in the spacing, with b=d+1 and c=b+1. -/
def BCnJ (Q : X → X → Prop) (e o d b c n z : X) : Prop :=
  ∃ x y u a r, BCnL Q e o n d x ∧ BCnL Q e o n b y ∧ BCnL Q e o n c u ∧
    IntrinsicSum Q y a x ∧ IntrinsicSum Q u r y ∧ IntrinsicSum Q r z a

/-- The discrepancy x-y is bounded in magnitude by a count h. -/
def BCnGap (Q : X → X → Prop) (e o x y h : X) : Prop :=
  ∃ v, IntrinsicSum Q y v x ∧ Box Q e o v h

#print axioms BCnL
#print axioms BCnT
#print axioms BCnC
#print axioms BCnV
#print axioms BCnJ
#print axioms BCnGap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
