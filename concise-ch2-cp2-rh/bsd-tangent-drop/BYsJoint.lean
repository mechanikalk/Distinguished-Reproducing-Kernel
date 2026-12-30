import BYsMarks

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

/-- The tangent cut and the signed readings use the same enlarged
    list. The prime exception is fixed before any layer is chosen. -/
def BYsJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ p q, IntrinsicSum Q e e p → IntrinsicSum Q p e q →
    ∀ s C F G i n, BYrMarks Q e o A B s C F G → BCuList Q e o A B i G →
      IntrinsicSum Q i e n → rpow_at Q e o q s n →
      BCuOutput Q e o A B h n G ∧
      ∀ k x b, IntrinsicSum Q s e k → BUPoint Q e o A B x b → BUFree Q e o A B C x →
        ∃ H m N l, BYrMarks Q e o A B k (BUSpan Q e o A B C x) (BVInsert Q F x b) H ∧
          BCuList Q e o A B m H ∧ IntrinsicSum Q m e N ∧ rpow_at Q e o q k N ∧
          IntrinsicSum Q n n l ∧ IntrinsicSum Q l n N ∧
          (∃ y, IntrinsicSum Q y b o ∧ BYrTriple Q e o A B x y b G H) ∧
          (∀ a c, G a c → H a c) ∧
          (∃ t, BULine Q e o A B x x t ∧ ¬ SameRow Q x t ∧ BYsCut Q e o A B C x t ∧
            ∀ a c, G a c ↔ H a c ∧ BUSpan Q e o A B C t a) ∧
          BVOutside Q e o (BYrChange Q e o A B h n l N G H)

theorem bys_joint (w : rw_marked Q e o f M D P) : BYsJoint Q e o := by
  intro A B h hA hB mask nh p q two three s C F G i n marks path ie pow
  obtain ⟨output,more⟩ := byr_joint w A B h hA hB mask nh p q two three s C F G i n marks path ie pow
  refine ⟨output,?_⟩
  intro k x b sk pt free
  obtain ⟨H,m,N,l,next,list,me,power,nn,ln,⟨y,yb,rule⟩,sub,change⟩ := more k x b sk pt free
  have closed := (bu_closed w (bv_forget w (byr_pick marks)).1).2
  obtain ⟨⟨t,line,ne⟩,all⟩ := bys_all w hA hB mask nh closed ⟨b,pt⟩ free bu_seed free.1
  have cut := all t line ne
  exact ⟨H,m,N,l,next,list,me,power,nn,ln,⟨y,yb,rule⟩,sub,
    ⟨t,line,ne,cut,bys_marks w marks rule cut⟩,change⟩

#print axioms BYsJoint
#print axioms bys_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
