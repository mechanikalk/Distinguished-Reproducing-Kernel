import BYdDirect
import BYdCount
import BYdSeeds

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

/-- One and the same run gives the complete step constraints, the
    count recovered from its two outputs, and both square tests.
    The exclusion precedes all thresholds and endpoints. -/
def BYdJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i C, BUChain Q e o A B i C →
      ∃ F G, ∃ T : X → Prop, BVPick Q e o A B i C F ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        (∀ x, T x ↔ ∃ y, F x y) ∧
        (∀ j H s, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          rc_count Q e o s → ¬ SameRow Q s o →
            BZkChain Q e o (BYdSpan Q e o A B j H s) i T ∧
            (∀ z, BYdSpan Q e o A B j H s T z ↔ C z) ∧
            ∀ x, BZkStep Q (BYdSpan Q e o A B j H s) T x ↔
              BULive Q e o A B x ∧ BUFree Q e o A B C x) ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
            BZkChain Q e o (BYdSpan Q e o A B i G s) i T ∧
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdAll Q e o A B i G s) ∧
            ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
              ¬ CountDvd Q e o p t ∧ BPySteps Q e o A B h p i C F G ∧ BYdAt Q e o A B h i G p ∧
              (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdSmall Q e o A B p i F G) ∧
              ∀ n u y, rc_count Q e o n → ¬ SameRow Q n o →
                BMvRead Q e o A B p i (fun _ _ => False) G n u →
                BKAt Q e o G n p y → ¬ SameRow Q y o →
                  (∃ v, BMvRead Q e o A B p i F G n v) ∧
                  ∀ v j z, BMvRead Q e o A B p i F G n v → am_mul Q e o j y z →
                    (IntrinsicSum Q v z u ↔ SameRow Q j i)

theorem byd_joint (w : rw_marked Q e o f M D P) : BYdJoint Q e o := by
  intro A B h hA hB mask nh i C chain
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨T,seeds,across⟩ := byd_seeds w hA hB mask nh pick
  refine ⟨F,G,T,pick,path,seeds,across,?_⟩
  intro t ht nt
  obtain ⟨r,hr,nr,run⟩ := bv_join w (bv_keep ht nt) steps
  obtain ⟨s,hs,ns,_,all,test⟩ := byd_core w A B h hA hB mask nh i G path r hr nr
  refine ⟨s,hs,ns,(across i G s path hs ns).1,all,?_⟩
  intro p hp ps
  obtain ⟨pr,_,localTest,fixed⟩ := test p hp ps
  obtain ⟨pt,actual⟩ := run p hp pr
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,c,l,pp,scan,_⟩ := bv_first grid
  have first : BARead Q e o A B p (fun _ _ => False) c l := ⟨m,pp,scan⟩
  obtain ⟨b,d,last,bc⟩ := bmv_cells w actual first
  refine ⟨pt,actual,localTest,fixed F b d last,?_⟩
  intro n u y hn nn base atp ny
  exact ⟨(byd_supply w data hp hi last hn nn).1,fun _ _ _ obs prod =>
    byd_count w data hp hi first last bc hn nn atp ny base obs prod⟩

#print axioms BYdJoint
#print axioms byd_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
