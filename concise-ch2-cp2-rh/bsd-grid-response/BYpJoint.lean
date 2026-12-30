import BYpSpan
import BYpCutoff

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

/-- Actual signed tests with a fixed family. The factor l is fixed
    before the family. Both equivalences use the same depth i and row G. -/
def BYpJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ q, CountPrime Q e o q ∧ ¬ CountDvd Q e o q h ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∃ l, rc_count Q e o l ∧ BYpGrowth Q e o q G l ∧
      ∀ j C F, BVPick Q e o A B j C F →
        BYpAcross Q e o A B i F G l ∧ BYpCutoff Q e o A B i F G l ∧
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔
          BVOutside Q e o (fun p => BYpQuiet Q e o A B p i F G)) ∧
        (∀ s, BUIndependent Q e o A B s ↔ ∃ T, BZkChain Q e o (BYpSpan Q e o A B i F G) s T) ∧
        ∃ T, (∀ x, T x ↔ ∃ y, F x y) ∧ (∀ z, BYpSpan Q e o A B i F G T z ↔ C z) ∧
          ∀ x, BZkStep Q (BYpSpan Q e o A B i F G) T x ↔
            BULive Q e o A B x ∧ BUFree Q e o A B C x

theorem byp_joint (w : rw_marked Q e o f M D P) (core : BYpCore Q e o) :
    BYpJoint Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨_,_,⟨q,hq,keep,tq⟩,all⟩ := core A B h hA hB mask nh
  refine ⟨q,hq,keep,?_⟩
  intro i G path
  obtain ⟨l,hl,growth⟩ := all q hq keep tq i G path
  refine ⟨l,hl,growth,?_⟩
  intro j C F pick
  have across := byp_across w hA hB mask nh pick path growth
  exact ⟨across,byp_cutoff w hA hB mask nh pick path hl growth,
    byp_fades w hA hB mask nh pick path,byp_rank w hA hB mask nh pick path across⟩

/-- No preliminary choice of a rational point or a chain is required. -/
def BYpEmpty (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i, rc_count Q e o i → ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      (BUIndependent Q e o A B i ↔
        ∃ T, BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) i T) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔
        BVOutside Q e o (fun p => BYpQuiet Q e o A B p i (fun _ _ => False) G))

theorem byp_empty (joint : BYpJoint Q e o) : BYpEmpty Q e o := by
  intro A B h hA hB mask nh i hi
  obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A B h) hi
  obtain ⟨_,_,_,all⟩ := joint A B h hA hB mask nh
  obtain ⟨_,_,_,read⟩ := all i G path
  obtain ⟨_,_,fade,rank,_⟩ := read o (fun _ => False) (fun _ _ => False)
    (fun _ start _ => start o am_refl)
  exact ⟨G,path,rank i,fade⟩

#print axioms BYpJoint
#print axioms byp_joint
#print axioms BYpEmpty
#print axioms byp_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
