import BYeChange
import BYeCompare
import BYeGrid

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

/-- The two abscissas come from the actual step, before specifying the
    layer, magnification or prime. At both high hits even the magnified
    change of that layer is an admissible error in the position sums. -/
def BYeJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ C z, BUClosed Q e o A B C → BULive Q e o A B z → BUFree Q e o A B C z →
    ∃ x u, BUSpan Q e o A B C z x ∧ ¬ C x ∧ BUSpan Q e o A B C x u ∧ ¬ C u ∧
      ¬ BUSpan Q e o A B C u x ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
          ∀ m, am_mul Q e o p p m → BYeGrid Q e o f K L A B h p m ∧
            ∃ t s a k, BYeColumn Q e o A B p m x t ∧ BYeColumn Q e o A B p m u s ∧
              BGdPins Q e o f K L A B p t s ∧
              BSmSize Q e o (BOScan Q e o G o) p a ∧ am_mul Q e o d a k ∧
              (∀ b, BSmSize Q e o (BOScan Q e o G o) p b → SameRow Q a b) ∧
              (∀ n y v, rc_count Q e o n → IntrinsicSum Q n e p →
                BOTotal Q e o G n y → BOTotal Q e o G p v →
                IntrinsicSum Q y a v ∨ IntrinsicSum Q v a y) ∧
              BYeCompare Q e o f K L A B h p t s k ∧
              ∀ b r l, rc_count Q e o b → IntrinsicSum Q b b r → IntrinsicSum Q r r l →
                Within Q e o l m → BYeCompare Q e o f K L A B h p t s b)

theorem bye_joint (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : BYeJoint Q e o f K L := by
  intro A B h hA hB mask nh C z closed pt free
  obtain ⟨x,u,zx,nx,xu,nu,ux,cols⟩ := bye_pins w kc lc hA hB closed pt free
  refine ⟨x,u,zx,nx,xu,nu,ux,?_⟩
  intro i G path d hd nd
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have keep := bv_keep ((bu_mask w hA hB).2 h mask).1 nh
  have quarter := bye_quarter w (bcv_first w hA hB mask nh path) hd nd
  refine bv_map (bv_join w keep (bv_join w cols quarter)) ?_
  rintro p hp ⟨ph,pair,bound⟩
  refine ⟨ph,?_⟩
  intro m pp
  obtain ⟨t,s,left,right,pins⟩ := pair m pp
  obtain ⟨a,mag,unique,step⟩ := bye_change w data hp
  obtain ⟨k,hk,da⟩ := cd_mul w hd mag.1
  obtain ⟨r,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨l,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  exact ⟨bye_grid w kc lc hA hB mask hp ph pp,t,s,a,k,left,right,pins,mag,da,unique,step,
    bye_compare w kc lc hA hB mask hp left right pins hk kk rr (bound m a k r l pp mag da kk rr),
    fun _ _ _ => bye_compare w kc lc hA hB mask hp left right pins⟩

#print axioms BYeJoint
#print axioms bye_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
