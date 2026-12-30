import BYmMarks
import BYmPass
import BSpFactor
import BFsPrime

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

/-- Both tests on the actual layer. Its outer prime values are absent
    from the two right-hand sides. -/
def BYmJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h i : X) (G : X → X → Prop) : Prop :=
  (BUIndependent Q e o A B i ↔ BYmMarks Q e o f K L A B h G) ∧
  (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYmPass Q e o (BUCoeff Q e o A B h) G) ∧
  (BYmPass Q e o (BUCoeff Q e o A B h) G ↔ BYmEvery Q e o G i) ∧
  ∀ n r, rc_count Q e o n → BYlCut Q e o n r →
    (∃ v, BYmRead Q e o (BUCoeff Q e o A B h) G n r v) ∧
    ∀ v, BYmRead Q e o (BUCoeff Q e o A B h) G n r v →
      ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
        ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x

theorem bym_joint (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYmJoint Q e o f K L A B h i G := by
  have src := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨hi,data⟩ := bo_layer w src path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have pass := bym_pass w src one path fac
  exact ⟨bym_marks w sol ee kc lc hA hB mask nh path,
    (bfs_thin w src path).trans pass,pass.symm.trans (bym_every w data hi),
    fun _ _ => bym_restore w src one path fac⟩

#print axioms BYmJoint
#print axioms bym_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
