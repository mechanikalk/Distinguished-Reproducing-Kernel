import BYsCommon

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

/-- The original and the tangent give strict nested spans at the same
    depth. Their signed lists meet exactly in the old list. Even after
    this restriction the two complement counts agree at every retained
    prime outside one finite exception. -/
def BYsTogether (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ p q, IntrinsicSum Q e e p → IntrinsicSum Q p e q →
    ∀ s C F G i n, BYrMarks Q e o A B s C F G → BCuList Q e o A B i G →
      IntrinsicSum Q i e n → rpow_at Q e o q s n →
    ∀ k x b, IntrinsicSum Q s e k → BUPoint Q e o A B x b → BUFree Q e o A B C x →
      ∃ t v H I m j l N, BULine Q e o A B x x t ∧ BYsCut Q e o A B C x t ∧
        BUPoint Q e o A B t v ∧ BUFree Q e o A B C t ∧
        BYrMarks Q e o A B k (BUSpan Q e o A B C x) (BVInsert Q F x b) H ∧
        BYrMarks Q e o A B k (BUSpan Q e o A B C t) (BVInsert Q F t v) I ∧
        BCuList Q e o A B m H ∧ BCuList Q e o A B j I ∧
        IntrinsicSum Q m e N ∧ IntrinsicSum Q j e N ∧ rpow_at Q e o q k N ∧
        IntrinsicSum Q n n l ∧ IntrinsicSum Q l n N ∧
        (∀ a c, G a c ↔ H a c ∧ I a c) ∧
        BVOutside Q e o (BYsCommon Q e o A B h n l N G H I)

theorem bys_together (w : rw_marked Q e o f M D P)
    (joint : BYsJoint Q e o) : BYsTogether Q e o := by
  intro A B h hA hB mask nh p q two three s C F G i n marks path ie pow k x b sk pt free
  have more := (joint A B h hA hB mask nh p q two three s C F G i n marks path ie pow).2
  obtain ⟨H,m,N,l,first,list,me,power,nn,ln,_,_,⟨t,line,_,cut,meet⟩,change⟩ := more k x b sk pt free
  have fresh := bu_replace free cut.1 cut.2.1
  obtain ⟨_,_,v,_,_,chord⟩ := byr_chord w line
  have live := chord.2.2.1
  obtain ⟨I,j,_,_,second,other,je,_,nn',ln',_,sub,_,_⟩ := more k t v sk live fresh
  have grp := an_group w
  have eq := grp.single ((ag_rows w (grp.single nn' nn) am_refl am_refl).mp ln') ln
  have toN := (ag_rows w am_refl am_refl eq).mp je
  have next := byr_change w hA hB mask nh path ie other toN ln
  refine ⟨t,v,H,I,m,j,l,N,line,cut,live,fresh,first,second,list,other,me,toN,
    power,nn,ln,?_,bys_common w hA hB change next⟩
  intro a c
  exact ⟨fun old => ⟨((meet a c).mp old).1,sub a c old⟩,
    fun both => (meet a c).mpr ⟨both.1,(byr_marks w second).2.1 a c both.2⟩⟩

#print axioms BYsTogether
#print axioms bys_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
