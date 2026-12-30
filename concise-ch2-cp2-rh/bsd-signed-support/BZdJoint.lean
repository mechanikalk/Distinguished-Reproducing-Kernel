import BZdCore
import BZdPair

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

/-- The observed loss at the prime tests each replacement. The same
    surviving counts govern all the subsequent signed comparisons. -/
def BZdJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
  ∀ j l k, rc_count Q e o j → rc_count Q e o l → IntrinsicSum Q j l i → rc_count Q e o k →
    (BUIndependent Q e o A B i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p h ∧
              ∃ z, BZdCells Q e o A B p p e p z (fun x y => I x y ∨ J x y) G) ∧
            BZdPair Q e o A B r (fun x y => I x y ∨ J x y) G ∧
            BZdLarge Q e o k r G ∧
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZdQuiet Q e o k r G))

theorem bzd_joint (w : rw_marked Q e o f M D P) : BZdJoint Q e o := by
  intro A B h hA hB mask nh i G path j l k hj hl jl hk
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  constructor
  · intro ind
    obtain ⟨C,D,F,R,left,right,all⟩ := (bzb_together w hA hB mask nh path hj hl jl).mp ind
    refine ⟨C,D,F,R,left,right,?_⟩
    intro T U I J sub₁ sub₂
    obtain ⟨g,hg,ng,old,_⟩ := all T U I J sub₁ sub₂
    obtain ⟨r,hr,nr,skip,large,test⟩ :=
      (bzd_core w A B h hA hB mask nh i G path).2.2 k g hk hg ng
    have marks : BZbMarks Q e o A B h r (fun x y => I x y ∨ J x y) G :=
      fun p hp miss => old p hp (skip p hp miss)
    refine ⟨r,hr,nr,?_,bzd_pair w data one fac marks,large,test⟩
    intro p hp miss
    have inside := bfs_keep w (bsp_rough_data w data hr nr) (bfs_inside w hp.1)
    have mult := bfs_keep w inside (bic_test w hp.1)
    obtain ⟨z,obs⟩ := (bo_sum_data w (bo_sum_data w mult)).1 p hp.1 hp.2.1
    exact ⟨(marks p hp miss).1,z,bzd_cells w data one fac marks hp.1 hp (count_one w)
      (fun pe => bsp_avoid_unit w e p hp pe pe) (am_one_right w (cd_axis w hp.1)) miss
      (fun q hq qe => (bsp_avoid_unit w e q hq qe qe).elim) obs⟩
  rintro ⟨C,D,F,R,left,right,all⟩
  refine (byy_rank w hA hB mask nh path hj hl jl).mpr ⟨C,D,F,R,left,right,?_⟩
  intro T U I J sub₁ sub₂
  obtain ⟨r,hr,nr,cells,_⟩ := all T U I J sub₁ sub₂
  obtain ⟨p,_,hp,_,skip⟩ := bv_witness w (bv_keep hr nr)
  obtain ⟨keep,_,_,c,d,a,read,pa,ca,_⟩ := cells p hp skip
  exact ⟨p,hp,keep,(bzb_cells w hA hB mask path hp keep).mpr ⟨c,d,a,read,pa,ca⟩⟩

#print axioms BZdJoint
#print axioms bzd_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
