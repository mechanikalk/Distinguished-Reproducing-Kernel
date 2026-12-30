import BZcCore
import BZcEdge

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Both lists are chosen on one equation. For each admissible pair
    of replacements one set of exceptions serves all the tests. -/
def BZcJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
  ∀ j l k, rc_count Q e o j → rc_count Q e o l → IntrinsicSum Q j l i →
    rc_count Q e o k → ¬ SameRow Q k o →
    (BUIndependent Q e o A B i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
            BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G ∧
            BZcEdge Q e o A B r (fun x y => I x y ∨ J x y) G ∧
            BZcUniform Q e o k r G ∧ BZcLate Q e o k r G ∧
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G G) ∧
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZcTest Q e o k r G (BSpRough Q e o r G)))

theorem bzc_joint (w : rw_marked Q e o f M D P) : BZcJoint Q e o := by
  intro A B h hA hB mask nh i G path j l k hj hl jl hk nk
  have rank := bzb_together w hA hB mask nh path hj hl jl
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  constructor
  · intro ind
    obtain ⟨C,D,F,R,left,right,all⟩ := rank.mp ind
    refine ⟨C,D,F,R,left,right,?_⟩
    intro T U I J sub₁ sub₂
    obtain ⟨g,hg,ng,old,_⟩ := all T U I J sub₁ sub₂
    obtain ⟨r,hr,nr,skip,bound,late,_,_,tests⟩ :=
      bzc_core w A B h hA hB mask nh i G path k g hk nk hg ng
    have marks : BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G :=
      fun p hp miss => old p hp (skip p hp miss)
    exact ⟨r,hr,nr,marks,bzc_edge w data one marks,bound,late,tests⟩
  rintro ⟨C,D,F,R,left,right,all⟩
  refine (byy_rank w hA hB mask nh path hj hl jl).mpr ⟨C,D,F,R,left,right,?_⟩
  intro T U I J sub₁ sub₂
  obtain ⟨r,hr,nr,marks,_⟩ := all T U I J sub₁ sub₂
  obtain ⟨p,_,hp,_,miss⟩ := bv_witness w (bv_keep hr nr)
  obtain ⟨keep,c,d,a,read,pa,ca,_⟩ := marks p hp miss
  exact ⟨p,hp,keep,(bzb_cells w hA hB mask path hp keep).mpr ⟨c,d,a,read,pa,ca⟩⟩

#print axioms BZcJoint
#print axioms bzc_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
