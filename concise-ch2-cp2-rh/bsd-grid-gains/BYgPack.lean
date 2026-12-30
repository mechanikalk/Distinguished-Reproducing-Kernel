import BYeGrid
import BHwMax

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

/-- Distinct signed pairs from one box. Each pair must be observed,
    and its first coordinate recovered by the bounded line rule. -/
def BYgPack (Q : X → X → Prop) (e o r : X) (H : X → X → Prop)
    (C : X → Prop) (n : X) : Prop :=
  ∃ F, BCeList Q e o r n F ∧ ∀ x y, F x y → H x y ∧ BZkRead Q e o r C H x

/-- Compare attainable sizes only, up through the measured count c.
    The new list need not retain the members of the old one. -/
def BYgGain (Q : X → X → Prop) (e o r c k : X) (H : X → X → Prop)
    (C J : X → Prop) : Prop :=
  ∀ n d, rc_count Q e o n → Within Q e o n c → IntrinsicSum Q n k d →
    BYgPack Q e o r H C n → BYgPack Q e o r H J d

theorem byg_pack (w : rw_marked Q e o f M D P)
    (eq : ∀ x y, BCeIn Q e o r x y → (H x y ↔ I x y))
    (pack : BYgPack Q e o r H C n) : BYgPack Q e o r I C n := by
  obtain ⟨F,list,seen⟩ := pack
  exact ⟨F,list,fun x y xy => ⟨(eq x y (bce_member w list xy)).mp (seen x y xy).1,
    bzk_extend w (bo_inside w) (fun a b h => (eq a b h).mp) (seen x y xy).2⟩⟩

theorem byg_gain (w : rw_marked Q e o f M D P)
    (eq : ∀ x y, BCeIn Q e o r x y → (H x y ↔ I x y)) :
    BYgGain Q e o r c k H C H' ↔ BYgGain Q e o r c k I C H' := by
  have rev := fun x y (h : BCeIn Q e o r x y) => (eq x y h).symm
  exact ⟨fun up n d hn nc nd a => byg_pack w eq (up n d hn nc nd (byg_pack w rev a)),
    fun up n d hn nc nd a => byg_pack w rev (up n d hn nc nd (byg_pack w eq a))⟩

/-- Read the capacity from three consecutive totals of one actual
    layer. The radius is the greatest one fitting that same prime. -/
def BYgGrid (Q : X → X → Prop) (e o A B h i : X) (G : X → X → Prop)
    (p m r c : X) : Prop :=
  CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
    BHwMax Q e o A B p r ∧ rc_count Q e o c ∧
    ∃ v t, BGdJump Q e o (BOTotal Q e o G) p v ∧
      IntrinsicSum Q p i t ∧ IntrinsicSum Q c v t

#print axioms BYgPack
#print axioms BYgGain
#print axioms byg_pack
#print axioms byg_gain
#print axioms BYgGrid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
