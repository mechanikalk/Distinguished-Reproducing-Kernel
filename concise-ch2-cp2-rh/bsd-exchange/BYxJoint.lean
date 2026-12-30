import BYxRank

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

/-- Both orders of the very same clearance test. The shorter
    selections are recovered on the given layer, at every split. -/
def BYxJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
      BVOutside Q e o (BYxExact Q e o A B r)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∃ l, rc_count Q e o l ∧
      (∀ s t k, rc_count Q e o s → rc_count Q e o t → IntrinsicSum Q s t k →
        (BUIndependent Q e o A B k ↔
          ∃ C H, BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) s C ∧
            BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) t H ∧
            BYxUniform Q e o A B i G C H)) ∧
      ∀ C H : X → Prop,
        (BYxUniform Q e o A B i G C H ↔
          ∀ z, BZkBox Q e o A B H z → ¬ BZkBox Q e o A B C z) ∧
        ∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
          (∃ z, BZkRead Q e o r C (BUPoint Q e o A B) z ∧
            BZkRead Q e o r H (BUPoint Q e o A B) z) →
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔
            BVOutside Q e o (fun p => ∃ b, rc_count Q e o b ∧
              BYxClear Q e o A B i G C H r p b)) ∧
          ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
            ∃ a b, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o n a ∧
              am_mul Q e o l n b ∧ Within Q e o a b ∧ BVOutside Q e o (fun p =>
                ∃ N v k, BYpRead Q e o A B p i (fun _ _ => False) G a N v k ∧
                  BYxMeet Q e o A B i G C H r p N v k)

theorem byx_joint (w : rw_marked Q e o f M D P) : BYxJoint Q e o := by
  intro A B h hA hB mask nh
  refine ⟨fun _ => byx_wide w,?_⟩
  intro i G path
  obtain ⟨_,_,⟨p,hp,keep,tp⟩,all⟩ := byp_core w A B h hA hB mask nh
  obtain ⟨l,hl,growth⟩ := all p hp keep tp i G path
  have empty : BVPick Q e o A B o (fun _ => False) (fun _ _ => False) :=
    fun _ start _ => start o am_refl
  have across := byp_across w hA hB mask nh empty path growth
  refine ⟨l,hl,fun _ _ _ => byx_rank w hA hB mask nh path across,?_⟩
  intro C H
  refine ⟨byx_uniform w hA hB mask path across,?_⟩
  intro r hr ar br common
  exact ⟨byx_tail w hA hB mask nh path hr ar br common,
    fun _ => byx_recur w hA hB mask path across hr ar br common⟩

#print axioms BYxJoint
#print axioms byx_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
